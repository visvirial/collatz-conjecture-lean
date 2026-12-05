import Lean
open Lean

/-!
# `alcheck`: checks of generated AL oleans that `leanchecker` does not make

`lake build alcheck`, then `lake env .lake/build/bin/alcheck [options] MODULE...` (the oleans are
found on `LEAN_PATH`, as for `leanchecker`). Used by `scripts/al_replay.sh`; for each `MODULE`:

1. **Parts.** `--form module` (default): `M.olean`, `M.olean.server` and `M.olean.private` must
   exist, all three with the `module` flag set; they are read together (the later parts point into
   the earlier ones). `--form classic`: `M.olean` without the flag, and no other part may exist.
   (`leanchecker` replays whatever parts exist: on a module olean without its private part it
   replays only the exported statements and exits 0, having checked no proof.)
2. **Consistency** (module form). Each constant of the exported and the server part must be in the
   private part with the same name, universe parameters and type, and be either identical to it or
   a non-`unsafe` axiom standing for a private *theorem* (Lean exports a theorem as an axiom of the
   same type). Hence every module compiled against the exported part is also valid against the
   private part. In every part, `constNames` must equal the names of `constants`.
3. **Kinds.** Every constant of the private part (all of a classic olean) must be a safe theorem or
   a safe definition: no `axiom`, `opaque`, inductive types, `unsafe` or `partial` declarations
   (`Lean.Replay` skips `unsafe` and `partial` ones).
4. **Replay** (`--replay`): the imports are loaded at `--level` (`exported`, the default in module
   form: only the exported parts of the direct imports and of their public imports, as a `module`
   compile loads them; `private`: everything, as `leanchecker`; the only level in classic form), and
   all constants of the private part are sent to the kernel (`Lean.Kernel.Environment.replay`).
5. **Axiom audit.** The axioms that the constants of the module use are collected from their
   values in the private part, transitively through the module's own constants. A constant of
   another generated module (name prefix `--gen PREFIX`, e.g. `ALGen.T28_59`) is not followed: its
   own module is audited by its own run (the driver checks that every generated import is audited).
   For any other imported constant (the library, Mathlib, core) the axiom list that Lean stored in
   that module's olean (`Lean.exportedAxiomsExt`, computed when the library was built locally) is
   used. Every axiom found must be `propext`, `Classical.choice` or `Quot.sound`. The axiom lists
   that Lean stores in the generated oleans themselves are never read.

Output: one line per module, `OK <module> consts=<n> replay=<yes|no> imports=<generated imports>`
or `FAIL <module>: <reason>`; the exit status is 0 only if every module passed. Trusted: the Lean
toolchain (olean reader, kernel), the oleans of the library and its dependencies (the axiom lists
of step 5 included), and the driver's bookkeeping (which modules to check, the generated-import
closure, the file hashes).
-/

/-- Reported failures. -/
abbrev CheckM := ExceptT String IO

structure Opts where
  form : String := "module"
  replay : Bool := false
  level : Option OLeanLevel := none
  gen : Name := .anonymous
  allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"

/-- The value of a definition or theorem (`ConstantInfo.value?` omits theorems by default). -/
def valueOf : ConstantInfo → Option Expr
  | .defnInfo v => some v.value | .thmInfo v => some v.value | .opaqueInfo v => some v.value
  | _ => none

/-- The axiom lists stored by `Lean.exportedAxiomsExt` in the imported modules (step 5). -/
unsafe def storedAxioms (env : Environment) : Std.HashMap Name (Array Name) := Id.run do
  let mut m : Std.HashMap Name (Array Name) := {}
  for data in env.header.moduleData do
    for (ext, es) in data.entries do
      -- the extension's (private) name in Lean/Util/CollectAxioms.lean
      if toString ext == "_private.Lean.Util.CollectAxioms.0.Lean.exportedAxiomsExt" then
        for e in es do
          let (n, axs) : Name × Array Name := unsafeCast e
          m := m.insert n axs
  return m

def dbg (s : String) : IO Unit := do
  if (← IO.getEnv "ALCHECK_DEBUG").isSome then IO.eprintln s

unsafe def checkModule (o : Opts) (module : Name) : CheckM (Nat × Bool × Array String) := do
  let mFile ← findOLean module
  unless ← mFile.pathExists do throw s!"{mFile} does not exist"
  let sFile := OLeanLevel.server.adjustFileName mFile
  let pFile := OLeanLevel.private.adjustFileName mFile
  let isMod := o.form == "module"
  -- 1. parts
  let fnames ← if isMod then do
      for f in [sFile, pFile] do
        unless ← f.pathExists do throw s!"{f} does not exist (module form needs all three parts)"
      pure #[mFile, sFile, pFile]
    else do
      for f in [sFile, pFile] do
        if ← f.pathExists then throw s!"{f} exists, but the module is checked in classic form"
      pure #[mFile]
  let parts ← readModuleDataParts fnames
  dbg "parts read"
  try
    for (d, _) in parts do
      if d.isModule != isMod then
        throw s!"module flag {d.isModule} in a part, expected {isMod} (--form {o.form})"
      if d.constNames.size != d.constants.size then throw "constNames and constants differ in size"
      for n in d.constNames, c in d.constants do
        if n != c.name then throw s!"constNames entry {n} names constant {c.name}"
    let some (prv, _) := parts.back? | throw "no data"
    let mut pm : Std.HashMap Name ConstantInfo := {}
    for c in prv.constants do pm := pm.insert c.name c
    -- 2. consistency of the exported and server parts with the private part
    for (d, _) in parts.pop do
      for c in d.constants do
        let some p := pm[c.name]? | throw s!"{c.name}: in a public part, not in the private part"
        if c == p then continue
        if c.levelParams != p.levelParams || c.type != p.type then
          throw s!"{c.name}: exported type differs from the private one"
        match c, p with
        | .axiomInfo a, .thmInfo _ => if a.isUnsafe then throw s!"{c.name}: unsafe axiom exported"
        | _, _ => throw s!"{c.name}: exported {kindOf c} differs from private {kindOf p}"
    dbg "consistency done"
    -- 3. kinds
    for c in prv.constants do
      match c with
      | .thmInfo _ => pure ()
      | .defnInfo v => if v.safety != .safe then throw s!"{c.name}: {repr v.safety} definition"
      | _ => throw s!"{c.name}: {kindOf c} (only theorems and safe definitions are allowed)"
    -- the environment of the imports
    let level := o.level.getD (if isMod then .exported else .private)
    if !isMod && level != .private then throw "classic form: only --level private"
    let (_, s) ← importModulesCore prv.imports (globalLevel := level) |>.run
    let env ← finalizeImport s prv.imports {} 0 false false (level := level)
      (isModule := level != .private)
    dbg "imported"
    try
      -- 4. replay
      if o.replay then
        discard <| env.toKernelEnv.replay pm
      dbg "replayed"
      -- 5. axiom audit
      let stored := storedAxioms env
      if stored.isEmpty then throw "no stored axiom lists in the imported oleans"
      dbg s!"stored {stored.size}"
      let kenv := env.toKernelEnv
      let mut axioms : NameSet := {}
      let mut seen : NameSet := {}
      let mut stack : Array Name := prv.constants.map (·.name)
      let mut genImports : NameSet := {}
      while h : stack.size > 0 do
        let n := stack.back
        stack := stack.pop
        if seen.contains n then continue
        seen := seen.insert n
        if let some c := pm[n]? then
          for e in [c.type] ++ (valueOf c).toList do
            for d in e.getUsedConstants do
              unless seen.contains d do stack := stack.push d
          continue
        let some idx := env.getModuleIdxFor? n
          | throw s!"{n}: used, but neither in the module nor imported"
        let mod := env.header.moduleNames[idx.toNat]!
        if o.gen.isPrefixOf mod && !o.gen.isAnonymous then
          genImports := genImports.insert mod
          continue
        match stored[n]? with
        | some axs => for a in axs do axioms := axioms.insert a
        | none =>
          -- the stored lists cover the exported constants of a module; anything else must be one
          -- of the core axioms (core oleans list them too) or is an error
          match kenv.find? n with
          | some (.axiomInfo _) => axioms := axioms.insert n
          | _ => throw s!"{n} (module {mod}): no stored axiom list"
      let bad := axioms.toList.filter (!o.allowed.contains ·)
      unless bad.isEmpty do throw s!"uses the axioms {bad}"
      let imps := prv.imports.filter (o.gen.isPrefixOf ·.module) |>.map (·.module)
      for m in genImports.toList do
        unless imps.contains m do throw s!"uses constants of {m}, which it does not import"
      return (prv.constants.size, o.replay, imps.map toString)
    finally
      -- the compacted regions of the oleans are not freed (freeing them while the runtime still
      -- holds references into them crashes); a process checks a few modules and exits
      pure ()
  finally
    pure ()

def parseLevel : String → Option OLeanLevel
  | "exported" => some .exported | "server" => some .server | "private" => some .private
  | _ => none

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let rec go (o : Opts) : List String → Except String (Opts × List String)
    | "--form" :: f :: r => if f == "module" || f == "classic" then go { o with form := f } r
                            else .error s!"bad --form {f}"
    | "--replay" :: r => go { o with replay := true } r
    | "--level" :: l :: r => match parseLevel l with
      | some l => go { o with level := some l } r | none => .error s!"bad --level {l}"
    | "--gen" :: p :: r => go { o with gen := p.toName } r
    | r => .ok (o, r)
  let (o, mods) ← match go {} args with
    | .ok x => pure x
    | .error e => IO.eprintln e; return 2
  if mods.isEmpty || o.gen.isAnonymous then
    IO.eprintln "usage: alcheck [--form module|classic] [--replay] [--level exported|private] \
      --gen PREFIX MODULE..."
    return 2
  let mut ok := true
  for m in mods do
    let r ← (checkModule o m.toName).run.toBaseIO
    match r with
    | .ok (.ok (n, rp, imps)) =>
      IO.println s!"OK {m} consts={n} replay={if rp then "yes" else "no"} \
        imports={",".intercalate imps.toList}"
    | .ok (.error e) => IO.println s!"FAIL {m}: {e}"; ok := false
    | .error e => IO.println s!"FAIL {m}: {e}"; ok := false
  return if ok then 0 else 1

import Collatz.Big40Defs

/-!
# Commands for the generated chunk modules of the `2^40` verification (no Mathlib)

* `big40_tree name F [b₀, …, bₙ] [h₁, …, hₙ]`, where `hᵢ : kallFrom F bᵢ₋₁ (bᵢ - bᵢ₋₁) = true`,
  declares `name : kallFrom F b₀ (bₙ - b₀) = true`, combined by a balanced binary tree of
  explicitly typed `Collatz.Big40.kallFrom_append` theorems (`name_t_i_j` for the inner nodes).
* `big40_chunk name F [b₀, …, bₙ]` first declares the leaves
  `name_l_i : kallFrom F bᵢ (bᵢ₊₁ - bᵢ) = true := by decide +kernel` and then combines them as
  `big40_tree` does.

These are macros: they only write theorem declarations, which the kernel checks as usual, and the
statement of every declaration is explicit. They keep the generated sources small (one list of
boundaries per module).
-/

namespace Collatz.Big40

open Lean in
/-- The declarations of a balanced tree over `leaves` (with boundaries `bs`), rooted at `root`. -/
def treeCmds (root : Name) (f : Term) (bs : Array Nat) (leaves : Array Ident) :
    MacroM (Array Command) := do
  let mut cmds : Array Command := #[]
  -- go i j returns the identifier proving `kallFrom f bs[i] (bs[j] - bs[i]) = true`
  let rec go (i j : Nat) (top : Bool) (fuel : Nat) (acc : Array Command) :
      MacroM (Ident × Array Command) := do
    match fuel with
    | 0 => Macro.throwError "big40_tree: recursion limit"
    | fuel + 1 =>
      if j = i + 1 && !top then
        return (leaves[i]!, acc)
      else if j = i + 1 then
        -- a single leaf as the root: restate it under the root name
        let nm := mkIdent root
        let lo := Syntax.mkNumLit (toString bs[i]!)
        let len := Syntax.mkNumLit (toString (bs[j]! - bs[i]!))
        let c ← `(command| theorem $nm : Collatz.kallFrom $f $lo $len = true := $(leaves[i]!))
        return (nm, acc.push c)
      else
        let mid := (i + j) / 2
        let (a, acc) ← go i mid false fuel acc
        let (b, acc) ← go mid j false fuel acc
        let nm := if top then mkIdent root
          else mkIdent (root ++ Name.mkSimple s!"t_{i}_{j}")
        let lo := Syntax.mkNumLit (toString bs[i]!)
        let l1 := Syntax.mkNumLit (toString (bs[mid]! - bs[i]!))
        let l2 := Syntax.mkNumLit (toString (bs[j]! - bs[mid]!))
        let len := Syntax.mkNumLit (toString (bs[j]! - bs[i]!))
        let c ← `(command| theorem $nm : Collatz.kallFrom $f $lo $len = true :=
          Collatz.Big40.kallFrom_append (f := $f) (lo := $lo) (l1 := $l1) (l2 := $l2) $a $b)
        return (nm, acc.push c)
  let (_, acc) ← go 0 leaves.size true (2 * leaves.size + 2) cmds
  cmds := acc
  return cmds

/-- See the module docstring. -/
syntax (name := big40Tree) "big40_tree " ident ppSpace term:max " [" num,* "]" " [" ident,* "]" :
  command

/-- See the module docstring. -/
syntax (name := big40Chunk) "big40_chunk " ident ppSpace term:max " [" num,* "]" : command

open Lean in
macro_rules
  | `(big40_tree $name $f [$bs,*] [$hs,*]) => do
    let bs := bs.getElems.map (·.getNat)
    let hs := hs.getElems
    if bs.size != hs.size + 1 || hs.size == 0 then
      Macro.throwError "big40_tree: need n + 1 boundaries for n ≥ 1 leaves"
    let cmds ← treeCmds name.getId f bs hs
    return mkNullNode cmds

open Lean in
macro_rules
  | `(big40_chunk $name $f [$bs,*]) => do
    let bs := bs.getElems.map (·.getNat)
    if bs.size < 2 then Macro.throwError "big40_chunk: need at least two boundaries"
    let mut cmds : Array Command := #[]
    let mut leaves : Array Ident := #[]
    for i in [0:bs.size - 1] do
      let nm := mkIdent (name.getId ++ Name.mkSimple s!"l_{i}")
      let lo := Syntax.mkNumLit (toString bs[i]!)
      let len := Syntax.mkNumLit (toString (bs[i + 1]! - bs[i]!))
      cmds := cmds.push (← `(command| theorem $nm : Collatz.kallFrom $f $lo $len = true := by
        decide +kernel))
      leaves := leaves.push nm
    let tree ← treeCmds name.getId f bs leaves
    return mkNullNode (cmds ++ tree)

end Collatz.Big40

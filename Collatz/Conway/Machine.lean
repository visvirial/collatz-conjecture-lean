import Mathlib

/-!
# Counter machines and a small structured language

* `Instr`, `step`: Minsky-style counter machines with absolute jump targets. A program is a
  `List Instr`; a program counter outside the list is a halting state (`step` is the identity).
* `Prog`, `Exec`: a structured language with `inc`, saturating `dec`, sequencing and
  `while r ≠ 0 do p`, with an inductive big-step semantics.
* `Prog.compile`: translation to counter machine code at a given base address, and the forward
  simulation theorem `Exec.reaches`.
-/

namespace Conway

/-- Counter machine instructions. Registers and jump targets are natural numbers. -/
inductive Instr
  /-- Increment register `r`, go to `j`. -/
  | inc (r j : ℕ)
  /-- If register `r` is nonzero, decrement it and go to `jnz`; otherwise go to `jz`. -/
  | dec (r jnz jz : ℕ)
  /-- Go to `j`. -/
  | goto (j : ℕ)
  deriving DecidableEq

/-- A counter machine configuration: program counter and register contents. -/
structure Cfg where
  pc : ℕ
  regs : ℕ → ℕ

/-- Execute one instruction. -/
def Instr.exec : Instr → (ℕ → ℕ) → Cfg
  | .inc r j, s => ⟨j, Function.update s r (s r + 1)⟩
  | .dec r jnz jz, s => if s r = 0 then ⟨jz, s⟩ else ⟨jnz, Function.update s r (s r - 1)⟩
  | .goto j, s => ⟨j, s⟩

/-- One step of a counter machine; configurations with `pc` outside the program are fixed. -/
def step (P : List Instr) (c : Cfg) : Cfg :=
  match P[c.pc]? with
  | some i => i.exec c.regs
  | none => c

/-- `c'` is reachable from `c` in some number of steps. -/
def Reaches (P : List Instr) (c c' : Cfg) : Prop := ∃ k, (step P)^[k] c = c'

/-- `c'` is reachable from `c` in a positive number of steps. -/
def Reaches₁ (P : List Instr) (c c' : Cfg) : Prop := ∃ k, 0 < k ∧ (step P)^[k] c = c'

theorem Reaches.refl (P : List Instr) (c : Cfg) : Reaches P c c := ⟨0, rfl⟩

theorem Reaches.trans {P : List Instr} {a b c : Cfg} (h₁ : Reaches P a b) (h₂ : Reaches P b c) :
    Reaches P a c := by
  obtain ⟨k₁, rfl⟩ := h₁
  obtain ⟨k₂, rfl⟩ := h₂
  exact ⟨k₂ + k₁, Function.iterate_add_apply _ _ _ _⟩

theorem Reaches₁.reaches {P : List Instr} {a b : Cfg} (h : Reaches₁ P a b) : Reaches P a b :=
  let ⟨k, _, hk⟩ := h; ⟨k, hk⟩

theorem Reaches₁.trans_reaches {P : List Instr} {a b c : Cfg} (h₁ : Reaches₁ P a b)
    (h₂ : Reaches P b c) : Reaches₁ P a c := by
  obtain ⟨k₁, hk₁, rfl⟩ := h₁
  obtain ⟨k₂, rfl⟩ := h₂
  exact ⟨k₂ + k₁, by omega, Function.iterate_add_apply _ _ _ _⟩

theorem Reaches.trans_reaches₁ {P : List Instr} {a b c : Cfg} (h₁ : Reaches P a b)
    (h₂ : Reaches₁ P b c) : Reaches₁ P a c := by
  obtain ⟨k₁, rfl⟩ := h₁
  obtain ⟨k₂, hk₂, rfl⟩ := h₂
  exact ⟨k₂ + k₁, by omega, Function.iterate_add_apply _ _ _ _⟩

theorem Reaches₁.single {P : List Instr} {c : Cfg} : Reaches₁ P c (step P c) :=
  ⟨1, Nat.one_pos, rfl⟩

/-! ### The structured language -/

/-- Structured counter programs. -/
inductive Prog
  | skip
  | inc (r : ℕ)
  /-- Saturating decrement. -/
  | dec (r : ℕ)
  | seq (p q : Prog)
  /-- `while r ≠ 0 do p`. -/
  | loop (r : ℕ) (p : Prog)

/-- Big-step semantics of structured programs. -/
inductive Exec : Prog → (ℕ → ℕ) → (ℕ → ℕ) → Prop
  | skip (s) : Exec .skip s s
  | inc (r s) : Exec (.inc r) s (Function.update s r (s r + 1))
  | dec (r s) : Exec (.dec r) s (Function.update s r (s r - 1))
  | seq {p q s s₁ s₂} : Exec p s s₁ → Exec q s₁ s₂ → Exec (.seq p q) s s₂
  | loop_zero {r p s} : s r = 0 → Exec (.loop r p) s s
  | loop_succ {r p s s₁ s₂} : s r ≠ 0 → Exec p s s₁ → Exec (.loop r p) s₁ s₂ →
      Exec (.loop r p) s s₂

namespace Prog

/-- Length of the compiled code. -/
def len : Prog → ℕ
  | .skip => 0
  | .inc _ => 1
  | .dec _ => 1
  | .seq p q => p.len + q.len
  | .loop _ p => p.len + 3

/-- Compile a structured program to counter machine code placed at address `base`.
`while r ≠ 0 do p` becomes
```
base       : dec r (base+1) exit
base+1     : inc r (base+2)
base+2 ... : p
           : goto base
exit = base + len p + 3
```
-/
def compile : Prog → ℕ → List Instr
  | .skip, _ => []
  | .inc r, base => [.inc r (base + 1)]
  | .dec r, base => [.dec r (base + 1) (base + 1)]
  | .seq p q, base => p.compile base ++ q.compile (base + p.len)
  | .loop r p, base =>
      [.dec r (base + 1) (base + p.len + 3), .inc r (base + 2)] ++ p.compile (base + 2) ++
        [.goto base]

theorem length_compile : ∀ (p : Prog) (base : ℕ), (p.compile base).length = p.len
  | .skip, _ => rfl
  | .inc _, _ => rfl
  | .dec _, _ => rfl
  | .seq p q, base => by
      simp [compile, len, length_compile p, length_compile q]
  | .loop r p, base => by
      simp [compile, len, length_compile p]

end Prog

/-- The code `l` sits in `P` at address `base`. -/
def Embeds (P : List Instr) (base : ℕ) (l : List Instr) : Prop :=
  ∀ i (h : i < l.length), P[base + i]? = some l[i]

theorem Embeds.append {P : List Instr} {base : ℕ} {l₁ l₂ : List Instr}
    (h : Embeds P base (l₁ ++ l₂)) : Embeds P base l₁ ∧ Embeds P (base + l₁.length) l₂ := by
  constructor
  · intro i hi
    have := h i (by simp; omega)
    rw [this, List.getElem_append_left hi]
  · intro i hi
    have := h (l₁.length + i) (by simp; omega)
    rw [← Nat.add_assoc] at this
    rw [this]
    simp

theorem Embeds.get {P : List Instr} {base : ℕ} {l : List Instr} (h : Embeds P base l)
    (i : ℕ) (hi : i < l.length) : P[base + i]? = some l[i] := h i hi

theorem step_of_embeds {P : List Instr} {base : ℕ} {l : List Instr} (h : Embeds P base l)
    (i : ℕ) (hi : i < l.length) (s : ℕ → ℕ) :
    step P ⟨base + i, s⟩ = l[i].exec s := by
  simp [step, h i hi]

theorem update_dec_inc (s : ℕ → ℕ) (r : ℕ) (h : s r ≠ 0) :
    Function.update (Function.update s r (s r - 1)) r
      (Function.update s r (s r - 1) r + 1) = s := by
  funext x
  by_cases hx : x = r
  · subst hx; simp; omega
  · simp [Function.update_of_ne hx]

namespace Prog

/-- One iteration of a compiled `while` loop. -/
theorem loop_iter {P : List Instr} {base r : ℕ} {p : Prog}
    (hE : Embeds P base ((loop r p).compile base)) {s s₁ : ℕ → ℕ} (hr : s r ≠ 0)
    (hp : Reaches P ⟨base + 2, s⟩ ⟨base + 2 + p.len, s₁⟩) :
    Reaches₁ P ⟨base, s⟩ ⟨base, s₁⟩ := by
  have e0 := hE 0 (by simp [compile])
  have e1 := hE 1 (by simp [compile])
  have e2 := hE (p.len + 2) (by simp [compile, length_compile])
  simp only [compile, Nat.add_zero] at e0 e1 e2
  rw [List.getElem_append_right (by simp [length_compile])] at e2
  simp only [List.length_append, length_compile, List.length_cons, List.length_nil] at e2
  have h0 : step P ⟨base, s⟩ = ⟨base + 1, Function.update s r (s r - 1)⟩ := by
    simp [step, e0, Instr.exec, hr]
  have h1 : step P ⟨base + 1, Function.update s r (s r - 1)⟩ = ⟨base + 2, s⟩ := by
    simp only [step, e1]
    simp [Instr.exec]; omega
  have h2 : step P ⟨base + 2 + p.len, s₁⟩ = ⟨base, s₁⟩ := by
    rw [show base + 2 + p.len = base + (p.len + 2) by omega]
    simp only [step, e2]
    simp [show p.len + 2 - (2 + p.len) = 0 by omega, Instr.exec]
  refine (Reaches₁.single.trans_reaches ?_)
  rw [h0]
  exact Reaches.trans ⟨1, by simpa using h1⟩ (hp.trans ⟨1, by simpa using h2⟩)

/-- Exit of a compiled `while` loop. -/
theorem loop_exit {P : List Instr} {base r : ℕ} {p : Prog}
    (hE : Embeds P base ((loop r p).compile base)) {s : ℕ → ℕ} (hr : s r = 0) :
    step P ⟨base, s⟩ = ⟨base + (loop r p).len, s⟩ := by
  have e0 := hE 0 (by simp [compile])
  simp only [compile, Nat.add_zero] at e0
  simp [step, e0, Instr.exec, hr, len]
  omega

end Prog

/-- Forward simulation: a terminating run of a structured program is reproduced by its
compiled code. -/
theorem Exec.reaches {p : Prog} {s s' : ℕ → ℕ} (h : Exec p s s') :
    ∀ {P : List Instr} {base : ℕ}, Embeds P base (p.compile base) →
      Reaches P ⟨base, s⟩ ⟨base + p.len, s'⟩ := by
  induction h with
  | skip s => intro P base _; exact ⟨0, by simp [Prog.len]⟩
  | inc r s =>
      intro P base hE
      exact ⟨1, by simpa [Prog.compile, Prog.len, Instr.exec] using
        step_of_embeds hE 0 (by simp [Prog.compile]) s⟩
  | dec r s =>
      intro P base hE
      refine ⟨1, ?_⟩
      have := step_of_embeds hE 0 (by simp [Prog.compile]) s
      simp only [Prog.compile, Nat.add_zero, List.getElem_cons_zero, Instr.exec] at this
      simp only [Function.iterate_one, this, Prog.len]
      split_ifs with h0
      · congr 1; funext x; by_cases hx : x = r
        · subst hx; simp [h0]
        · simp [Function.update_of_ne hx]
      · rfl
  | seq _ _ ih₁ ih₂ =>
      intro P base hE
      obtain ⟨h₁, h₂⟩ := hE.append
      rw [Prog.length_compile] at h₂
      have := (ih₁ h₁).trans (ih₂ h₂)
      simpa [Prog.len, Nat.add_assoc] using this
  | loop_zero hr =>
      intro P base hE
      exact ⟨1, by simpa using Prog.loop_exit hE hr⟩
  | @loop_succ r p s s₁ s₂ hr _ _ ihp ihl =>
      intro P base hE
      have hp : Embeds P (base + 2) (p.compile (base + 2)) := by
        have := hE
        simp only [Prog.compile] at this
        have := this.append.1.append.2
        simpa using this
      exact (Prog.loop_iter hE hr (ihp hp)).reaches.trans (ihl hE)

end Conway

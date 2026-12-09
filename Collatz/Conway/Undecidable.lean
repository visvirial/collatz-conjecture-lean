import Collatz.Conway.PrimrecCompile
import Collatz.Conway.Fractran

/-!
# Conway's theorem: reachability of `1` for generalized Collatz maps is undecidable

We build one counter program that, on input `m` in register `0`, searches for `y` with
`haltT m y = 0`, where `haltT m y = 0` iff the `m`-th partial recursive code halts on input `0`
within `y` steps (Mathlib's primitive recursive `evaln`). On success it clears its registers and
halts. Its FRACTRAN encoding `g` is a generalized Collatz map with `g n = a (n % p) * n`, and

  `(∃ k, g^[k] (start m) = 1) ↔ (eval (ofNat Code m) 0).Dom`,

with `start m = pr R * 2 ^ m` primitive recursive. Mathlib's `ComputablePred.halting_problem`
then shows that reachability of `1` is not decidable.
-/

namespace Conway

open Function Nat.Partrec Fractran

/-! ### Register bounds -/

namespace Prog

/-- One more than the largest register mentioned. -/
def bound : Prog → ℕ
  | .skip => 0
  | .inc r => r + 1
  | .dec r => r + 1
  | .seq p q => max p.bound q.bound
  | .loop r p => max (r + 1) p.bound

theorem regLt_compile {R : ℕ} : ∀ (p : Prog) (base : ℕ), p.bound ≤ R →
    ∀ i ∈ p.compile base, regLt R i
  | .skip, _, _, i, hi => by simp [compile] at hi
  | .inc r, base, h, i, hi => by
      simp [compile] at hi; subst hi; simp [regLt]; simp [bound] at h; omega
  | .dec r, base, h, i, hi => by
      simp [compile] at hi; subst hi; simp [regLt]; simp [bound] at h; omega
  | .seq p q, base, h, i, hi => by
      simp only [compile, List.mem_append] at hi
      simp only [bound, max_le_iff] at h
      rcases hi with hi | hi
      · exact regLt_compile p _ h.1 i hi
      · exact regLt_compile q _ h.2 i hi
  | .loop r p, base, h, i, hi => by
      simp only [compile, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hi
      simp only [bound, max_le_iff] at h
      rcases hi with ((hi | hi) | hi) | hi
      · subst hi; simp [regLt]; omega
      · subst hi; simp [regLt]; omega
      · exact regLt_compile p _ h.2 i hi
      · subst hi; simp [regLt]

/-- Clear the registers `< R`. -/
def clearAll (R : ℕ) : Prog := seqList ((List.range R).map clear)

theorem bound_seqList_clear (L : List ℕ) (R : ℕ) (h : ∀ r ∈ L, r < R) :
    (seqList (L.map clear)).bound ≤ R := by
  induction L with
  | nil => simp [seqList, bound]
  | cons a L ih =>
      have ha := h a (by simp)
      simp only [List.map_cons, seqList, bound]
      refine max_le ?_ (ih fun r hr => h r (by simp [hr]))
      simp [clear, transfer, incs, bound]; omega

theorem bound_clearAll (R : ℕ) : (clearAll R).bound ≤ R :=
  bound_seqList_clear _ R fun r hr => List.mem_range.1 hr

theorem exec_seqList_clear (L : List ℕ) (s : ℕ → ℕ) :
    Exec (seqList (L.map clear)) s (fun r => if r ∈ L then 0 else s r) := by
  induction L generalizing s with
  | nil => simpa [seqList] using Exec.skip s
  | cons a L ih =>
      refine Exec.seq (exec_clear a s) ?_
      convert ih _ using 1
      funext r
      by_cases h : r = a
      · subst h; simp
      · simp [h, update_of_ne h]

theorem exec_clearAll (R : ℕ) (s : ℕ → ℕ) :
    ∃ s', Exec (clearAll R) s s' ∧ ∀ r < R, s' r = 0 :=
  ⟨_, exec_seqList_clear _ s, fun r hr => by simp [hr]⟩

end Prog

open Prog

/-! ### The halting test -/

/-- `haltT m y = 0` iff the code `ofNat Code m` halts on input `0` within `y` steps. -/
def haltT (m y : ℕ) : ℕ :=
  bif (Code.evaln y (Denumerable.ofNat Code m) 0).isSome then 0 else 1

theorem haltT_primrec : Primrec₂ haltT := by
  unfold haltT
  refine Primrec.cond (Primrec.option_isSome.comp ?_) (Primrec.const 0) (Primrec.const 1)
  exact Code.primrec_evaln.comp ((Primrec.pair Primrec.snd
    ((Primrec.ofNat Code).comp Primrec.fst)).pair (Primrec.const 0))

theorem exists_haltT_iff (m : ℕ) :
    (∃ y, haltT m y = 0) ↔ (Code.eval (Denumerable.ofNat Code m) 0).Dom := by
  constructor
  · rintro ⟨y, hy⟩
    unfold haltT at hy
    cases h : Code.evaln y (Denumerable.ofNat Code m) 0 with
    | none => simp [h] at hy
    | some x => exact Part.dom_iff_mem.2 ⟨x, Code.evaln_sound h⟩
  · intro h
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.1 h
    obtain ⟨y, hy⟩ := Code.evaln_complete.1 hx
    exact ⟨y, by simp [haltT, Option.mem_def.1 hy]⟩

/-! ### The search machine -/

theorem exists_haltT_prog :
    ∃ p, Computes p (fun v => haltT v.head v.tail.head) ![0, 1] 2 3 :=
  exists_computes (Nat.Primrec'.prim_iff₂.2 haltT_primrec) _ _ _
    (fun i => by fin_cases i <;> simp) (by omega) (fun i => by fin_cases i <;> simp)

/-- A program computing `haltT (reg 0) (reg 1)` into register `2`. -/
noncomputable def pT : Prog := Classical.choose exists_haltT_prog

theorem pT_spec : Computes pT (fun v => haltT v.head v.tail.head) ![0, 1] 2 3 :=
  Classical.choose_spec exists_haltT_prog

/-- Loop body: `t := haltT m y; y := y + 1`. -/
noncomputable def body : Prog := .seq pT (.inc 1)

/-- `t := 1; while t ≠ 0 do body`. -/
noncomputable def search : Prog := .seq (.inc 2) (.loop 2 body)

/-- Number of registers. -/
noncomputable def nRegs : ℕ := search.bound

/-- The whole program: search, then clear all registers. -/
noncomputable def mainProg : Prog := .seq search (clearAll nRegs)

/-- The counter machine code. -/
noncomputable def code : List Instr := mainProg.compile 0

/-- The generalized Collatz map. -/
noncomputable def conwayMap : GenCollatz := toGen code nRegs

/-- The start value for input `m`. -/
noncomputable def start (m : ℕ) : ℕ := pr nRegs * 2 ^ m

theorem code_regLt : ∀ i ∈ code, regLt nRegs i :=
  regLt_compile mainProg 0 (by
    simp only [mainProg, bound, max_le_iff]; exact ⟨le_rfl, bound_clearAll _⟩)

theorem three_le_nRegs : 3 ≤ nRegs := by
  simp [nRegs, search, bound]

theorem embeds_self (P : List Instr) : Embeds P 0 P := fun i h => by
  simp [List.getElem?_eq_getElem h]

theorem embeds_loop : Embeds code 1 ((Prog.loop 2 body).compile 1) := by
  have key : ∀ P, Embeds P 0 (mainProg.compile 0) → Embeds P 1 ((loop 2 body).compile 1) := by
    intro P h
    simp only [mainProg, search, compile] at h
    have := h.append.1.append.2
    simpa [len, compile] using this
  exact key code (embeds_self code)

theorem embeds_body : Embeds code 3 (body.compile 3) := by
  have key : ∀ P, Embeds P 1 ((loop 2 body).compile 1) → Embeds P 3 (body.compile 3) := by
    intro P h
    simp only [compile] at h
    have := h.append.1.append.2
    simpa using this
  exact key code embeds_loop

theorem two_lt_length_code : 2 < code.length := by
  simp [code, length_compile, mainProg, search, len]; omega

/-- Initial register contents for input `m`. -/
def initRegs (m : ℕ) : ℕ → ℕ := fun r => if r = 0 then m else 0

theorem enc_init (m : ℕ) : enc nRegs ⟨0, initRegs m⟩ = start m := by
  have h0 : 0 < nRegs := by have := three_le_nRegs; omega
  simp only [enc, start, Nat.add_zero, regPart]
  congr 1
  rw [Finset.prod_eq_single 0 (fun r _ hr => by simp [initRegs, hr])
    (fun h => absurd (Finset.mem_range.2 h0) h)]
  simp [initRegs, Nat.nth_prime_zero_eq_two]

/-- One iteration of the search loop. -/
theorem body_exec (s : ℕ → ℕ) :
    ∃ s', Exec body s s' ∧ s' 0 = s 0 ∧ s' 1 = s 1 + 1 ∧ s' 2 = haltT (s 0) (s 1) := by
  obtain ⟨s₁, e₁, o₁, p₁⟩ := pT_spec s
  refine ⟨_, Exec.seq e₁ (Exec.inc 1 s₁), ?_, ?_, ?_⟩
  · simp [p₁ 0 (by omega) (by omega)]
  · simp [p₁ 1 (by omega) (by omega)]
  · simp [o₁, readVec]

/-- If some `y₀ ≥ y` has `haltT m y₀ = 0`, the search loop terminates. -/
theorem loop_terminates (m y₀ : ℕ) (hy₀ : haltT m y₀ = 0) :
    ∀ d (s : ℕ → ℕ), s 0 = m → s 1 + d = y₀ → ∃ s', Exec (.loop 2 body) s s' := by
  intro d
  induction d with
  | zero =>
      intro s h0 h1
      by_cases h2 : s 2 = 0
      · exact ⟨s, Exec.loop_zero h2⟩
      obtain ⟨s', e, e0, _, e2⟩ := body_exec s
      refine ⟨s', Exec.loop_succ h2 e (Exec.loop_zero ?_)⟩
      rw [e2, h0, show s 1 = y₀ by omega, hy₀]
  | succ d ih =>
      intro s h0 h1
      by_cases h2 : s 2 = 0
      · exact ⟨s, Exec.loop_zero h2⟩
      obtain ⟨s', e, e0, e1, _⟩ := body_exec s
      obtain ⟨s'', e'⟩ := ih s' (by rw [e0, h0]) (by omega)
      exact ⟨s'', Exec.loop_succ h2 e e'⟩

theorem reach_one_of_halts {m : ℕ} (h : ∃ y, haltT m y = 0) :
    ∃ k, conwayMap^[k] (start m) = 1 := by
  obtain ⟨y₀, hy₀⟩ := h
  have e₁ := Exec.inc 2 (initRegs m)
  obtain ⟨s₂, e₂⟩ := loop_terminates m y₀ hy₀ y₀
    (update (initRegs m) 2 (initRegs m 2 + 1)) (by simp [initRegs]) (by simp [initRegs])
  obtain ⟨s₃, e₃, h₃⟩ := exec_clearAll nRegs s₂
  have e : Exec mainProg (initRegs m) s₃ := Exec.seq (Exec.seq e₁ e₂) e₃
  have hr := e.reaches (P := code) (base := 0) (embeds_self code)
  rw [Nat.zero_add, ← length_compile mainProg 0] at hr
  obtain ⟨k, hk⟩ := toGen_reaches_halt code_regLt hr
  refine ⟨k + 1, ?_⟩
  rw [iterate_succ_apply', ← enc_init, conwayMap, hk]
  exact toGen_halt code nRegs h₃

/-- Without a halting witness, the search loop is visited at arbitrarily late times. -/
theorem visits_loop {m : ℕ} (h : ∀ y, haltT m y ≠ 0) :
    ∀ y, ∃ s k, y ≤ k ∧ (step code)^[k] ⟨0, initRegs m⟩ = ⟨1, s⟩ ∧ s 0 = m ∧ s 2 ≠ 0 := by
  intro y
  induction y with
  | zero =>
      refine ⟨update (initRegs m) 2 (initRegs m 2 + 1), 1, by omega, ?_, by simp [initRegs],
        by simp⟩
      have := step_of_embeds (embeds_self code) 0 (by have := two_lt_length_code; omega)
        (initRegs m)
      simp only [Nat.zero_add] at this
      rw [Function.iterate_one, this]
      simp [code, mainProg, search, compile, Instr.exec]
  | succ y ih =>
      obtain ⟨s, k, hk, hrun, hs0, hs2⟩ := ih
      obtain ⟨s', e, e0, _, e2⟩ := body_exec s
      have hb := e.reaches embeds_body
      have hl := loop_iter embeds_loop hs2 hb
      obtain ⟨k', hk', hrun'⟩ := hl
      refine ⟨s', k' + k, by omega, ?_, by rw [e0, hs0], ?_⟩
      · rw [Function.iterate_add_apply, hrun, hrun']
      · rw [e2, hs0]; exact h _

theorem halts_of_reach_one {m : ℕ} (h : ∃ k, conwayMap^[k] (start m) = 1) :
    ∃ y, haltT m y = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨N, hN⟩ := h
  obtain ⟨s, k, hk, hrun, _, _⟩ := visits_loop hne N
  have hpc : ((step code)^[k] ⟨0, initRegs m⟩).pc < code.length := by
    rw [hrun]; have := two_lt_length_code; simp; omega
  have hsim := toGen_reaches (R := nRegs) code_regLt hpc
  rw [hrun, enc_init] at hsim
  have h1 : conwayMap^[k] (start m) = 1 := by
    rw [show k = (k - N) + N by omega, iterate_add_apply, hN]
    exact iterate_fixed (toGen_one code nRegs) _
  exact enc_ne_one nRegs _ (hsim.symm.trans h1)

theorem reach_one_iff (m : ℕ) :
    (∃ k, conwayMap^[k] (start m) = 1) ↔ (Code.eval (Denumerable.ofNat Code m) 0).Dom :=
  ⟨fun h => (exists_haltT_iff m).1 (halts_of_reach_one h),
    fun h => reach_one_of_halts ((exists_haltT_iff m).2 h)⟩

theorem start_primrec : Primrec start := by
  unfold start
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact Primrec.nat_mul.comp (Primrec.const _) (hpow.comp (Primrec.const 2) Primrec.id)

/-- Reachability of `1` under `conwayMap` is not decidable. -/
theorem conwayMap_undecidable : ¬ComputablePred fun n : ℕ => ∃ k, conwayMap^[k] n = 1 := by
  intro hc
  obtain ⟨f, hf, hfe⟩ := ComputablePred.computable_iff.1 hc
  apply ComputablePred.halting_problem 0
  refine ComputablePred.computable_iff.2
    ⟨fun c => f (start (Encodable.encode c)), hf.comp
      (start_primrec.to_comp.comp Computable.encode), ?_⟩
  funext c
  have h1 := reach_one_iff (Encodable.encode c)
  rw [Denumerable.ofNat_encode] at h1
  have h2 := congrFun hfe (start (Encodable.encode c))
  show (Code.eval c 0).Dom = (f (start (Encodable.encode c)) = true)
  rw [← propext h1]
  exact h2

/-- **Conway (1972).** There is a generalized Collatz map of Conway's pure form
`g n = a (n % p) * n` (all additive coefficients zero) for which it is undecidable whether the
orbit of a given `n` reaches `1`. -/
theorem exists_genCollatz_undecidable :
    ∃ g : GenCollatz, (∀ i, g.b i = 0) ∧ ¬ComputablePred fun n : ℕ => ∃ k, g^[k] n = 1 :=
  ⟨conwayMap, fun _ => rfl, conwayMap_undecidable⟩

end Conway

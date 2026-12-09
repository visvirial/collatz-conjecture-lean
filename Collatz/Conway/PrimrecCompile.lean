import Collatz.Conway.Machine

/-!
# Primitive recursive functions are computed by structured counter programs

We compile `Nat.Primrec'` (Mathlib's vector-style primitive recursive functions) to `Prog`.
Convention: the inputs are in registers `ι i`, the result goes to register `o`, and every
register `≥ b` is scratch. Compiled programs do not assume anything about scratch registers
(they clear what they use), and they leave every register `< b` other than `o` unchanged.
-/

namespace Conway

open Function

namespace Prog

/-- Increment each register of the list once. -/
def incs : List ℕ → Prog
  | [] => .skip
  | r :: l => .seq (.inc r) (incs l)

/-- `while x ≠ 0 do (x--; incs A)`: add `x` to every register of `A`, then `x = 0`. -/
def transfer (x : ℕ) (A : List ℕ) : Prog := .loop x (.seq (.dec x) (incs A))

/-- Set register `x` to `0`. -/
def clear (x : ℕ) : Prog := transfer x []

/-- Copy register `x` to `o`, using the temporary register `t`. -/
def copy (x o t : ℕ) : Prog :=
  .seq (clear o) (.seq (clear t) (.seq (transfer x [o, t]) (transfer t [x])))

/-- Run a list of programs in order. -/
def seqList : List Prog → Prog
  | [] => .skip
  | p :: l => .seq p (seqList l)

end Prog

open Prog

theorem exec_incs (A : List ℕ) (s : ℕ → ℕ) :
    Exec (incs A) s (fun r => s r + A.count r) := by
  induction A generalizing s with
  | nil => simpa [incs] using Exec.skip s
  | cons a A ih =>
      refine Exec.seq (Exec.inc a s) ?_
      convert ih _ using 1
      funext r
      by_cases h : r = a
      · subst h; simp; omega
      · simp [update_of_ne h, List.count_cons, Ne.symm h]

theorem exec_transfer (x : ℕ) (A : List ℕ) (hx : x ∉ A) (s : ℕ → ℕ) :
    Exec (transfer x A) s (fun r => if r = x then 0 else s r + A.count r * s x) := by
  unfold transfer
  generalize hn : s x = n
  induction n generalizing s with
  | zero =>
      convert Exec.loop_zero (p := .seq (.dec x) (incs A)) hn using 1
      funext r; split_ifs with h <;> simp [h, hn]
  | succ n ih =>
      have e1 := Exec.dec x s
      have e2 := exec_incs A (update s x (s x - 1))
      set s₂ : ℕ → ℕ := fun r => update s x (s x - 1) r + A.count r with hs₂
      have h2 : s₂ x = n := by
        simp [s₂, List.count_eq_zero_of_not_mem hx]; omega
      refine Exec.loop_succ (by omega) (Exec.seq e1 e2) ?_
      convert ih s₂ h2 using 1
      funext r
      by_cases h : r = x
      · simp [h]
      · simp [hs₂, h, update_of_ne h]; ring

theorem exec_clear (x : ℕ) (s : ℕ → ℕ) : Exec (clear x) s (update s x 0) := by
  unfold clear
  convert exec_transfer x [] (by simp) s using 1
  funext r; by_cases h : r = x <;> simp [h]

theorem exec_copy {x o t : ℕ} (hxo : x ≠ o) (hxt : x ≠ t) (hot : o ≠ t) (s : ℕ → ℕ) :
    Exec (copy x o t) s (update (update s o (s x)) t 0) := by
  refine Exec.seq (exec_clear o s) (Exec.seq (exec_clear t _) (Exec.seq
    (exec_transfer x [o, t] (by simp [hxo, hxt]) _) ?_))
  convert exec_transfer t [x] (by simp [Ne.symm hxt]) _ using 1
  funext r
  simp only [update_apply, List.count_cons, List.count_nil, beq_iff_eq]
  split_ifs <;> subst_vars <;> omega

/-- The input vector read from registers `ι`. -/
def readVec {n : ℕ} (s : ℕ → ℕ) (ι : Fin n → ℕ) : List.Vector ℕ n :=
  List.Vector.ofFn fun i => s (ι i)

theorem readVec_congr {n : ℕ} {s s' : ℕ → ℕ} {ι : Fin n → ℕ} (h : ∀ i, s' (ι i) = s (ι i)) :
    readVec s' ι = readVec s ι := by
  simp [readVec, h]

/-- `p` computes `f` with inputs `ι`, output `o` and scratch registers `≥ b`. -/
def Computes {n : ℕ} (p : Prog) (f : List.Vector ℕ n → ℕ) (ι : Fin n → ℕ) (o b : ℕ) : Prop :=
  ∀ s, ∃ s', Exec p s s' ∧ s' o = f (readVec s ι) ∧ ∀ r < b, r ≠ o → s' r = s r

theorem computes_copy {n : ℕ} (i : Fin n) (ι : Fin n → ℕ) (o b : ℕ) (hι : ∀ i, ι i < b)
    (ho : o < b) (hιo : ∀ i, ι i ≠ o) :
    Computes (copy (ι i) o b) (fun v => v.get i) ι o b := by
  intro s
  refine ⟨_, exec_copy (hιo i) (by have := hι i; omega) (by omega) s, ?_, ?_⟩
  · simp [readVec, List.Vector.get_ofFn, show o ≠ b by omega]
  · intro r hr hro
    simp [update_of_ne hro, show r ≠ b by omega]

theorem computes_seqList {m n : ℕ} (g : Fin n → List.Vector ℕ m → ℕ) (q : Fin n → Prog)
    (ι : Fin m → ℕ) (b : ℕ) (hι : ∀ i, ι i < b)
    (hq : ∀ i, Computes (q i) (g i) ι (b + i) (b + n)) (L : List (Fin n)) (s : ℕ → ℕ) :
    ∃ s', Exec (seqList (L.map q)) s s' ∧ (∀ i ∈ L, s' (b + i) = g i (readVec s ι)) ∧
      ∀ r < b + n, (∀ i ∈ L, r ≠ b + i) → s' r = s r := by
  induction L generalizing s with
  | nil => exact ⟨s, Exec.skip s, by simp, fun _ _ _ => rfl⟩
  | cons j L ih =>
      obtain ⟨s₁, e₁, o₁, p₁⟩ := hq j s
      obtain ⟨s', e', o', p'⟩ := ih s₁
      have hv : readVec s₁ ι = readVec s ι :=
        readVec_congr fun i => p₁ _ (by have := hι i; omega) (by have := hι i; omega)
      refine ⟨s', Exec.seq e₁ e', ?_, ?_⟩
      · intro i hi
        by_cases hiL : i ∈ L
        · rw [o' i hiL, hv]
        · have hij : i = j := by simpa [hiL] using hi
          subst hij
          rw [p' _ (by omega) (fun i' hi' => by
            intro h; apply hiL; have : (i' : ℕ) = i := by omega
            rw [Fin.ext this] at hi'; exact hi'), o₁]
      · intro r hr hrL
        rw [p' r hr (fun i hi => hrL i (by simp [hi])), p₁ r hr (hrL j (by simp))]

theorem computes_comp {m n : ℕ} {f : List.Vector ℕ n → ℕ} (g : Fin n → List.Vector ℕ m → ℕ)
    (pf : Prog) (q : Fin n → Prog) (ι : Fin m → ℕ) (o b : ℕ) (hι : ∀ i, ι i < b) (ho : o < b)
    (hq : ∀ i, Computes (q i) (g i) ι (b + i) (b + n))
    (hf : Computes pf f (fun i => b + i) o (b + n)) :
    Computes (.seq (seqList ((List.finRange n).map q)) pf)
      (fun a => f (List.Vector.ofFn fun i => g i a)) ι o b := by
  intro s
  obtain ⟨s₁, e₁, o₁, p₁⟩ := computes_seqList g q ι b hι hq (List.finRange n) s
  obtain ⟨s₂, e₂, o₂, p₂⟩ := hf s₁
  refine ⟨s₂, Exec.seq e₁ e₂, ?_, ?_⟩
  · rw [o₂]; congr 1
    simp [readVec, o₁]
  · intro r hr hro
    rw [p₂ r (by omega) hro, p₁ r (by omega) (fun i _ => by omega)]

/-- The loop body of the compiled primitive recursion. Registers: accumulator `b`, counter of
iterations done `b+1`, remaining iterations `b+2`, result of the step function `b+3`. -/
def precBody (pg : Prog) (b : ℕ) : Prog :=
  .seq (.dec (b + 2)) (.seq pg (.seq (clear b) (.seq (transfer (b + 3) [b]) (.inc (b + 1)))))

/-- The compiled primitive recursion (`x` is the recursion argument). -/
def precProg (pf pg : Prog) (x o b : ℕ) : Prog :=
  .seq pf (.seq (clear (b + 1)) (.seq (copy x (b + 2) (b + 4))
    (.seq (.loop (b + 2) (precBody pg b)) (copy b o (b + 4)))))

theorem readVec_cons {n : ℕ} (s : ℕ → ℕ) (a : ℕ) (κ : Fin n → ℕ) :
    readVec s (Fin.cons a κ : Fin (n + 1) → ℕ) = s a ::ᵥ readVec s κ := rfl

theorem computes_prec_loop {n : ℕ} {f : List.Vector ℕ n → ℕ} {g : List.Vector ℕ (n + 2) → ℕ}
    (pg : Prog) (κ : Fin n → ℕ) (b : ℕ) (hκ : ∀ i, κ i < b)
    (hg : Computes pg g (Fin.cons (b + 1) (Fin.cons b κ : Fin (n + 1) → ℕ)) (b + 3) (b + 5))
    (tail : List.Vector ℕ n) :
    ∀ (c : ℕ) (s : ℕ → ℕ), s (b + 2) = c →
      s b = Nat.rec (f tail) (fun y IH => g (y ::ᵥ IH ::ᵥ tail)) (s (b + 1)) →
      readVec s κ = tail →
      ∃ s', Exec (.loop (b + 2) (precBody pg b)) s s' ∧
        s' b = Nat.rec (f tail) (fun y IH => g (y ::ᵥ IH ::ᵥ tail)) (s (b + 1) + c) ∧
        ∀ r < b, s' r = s r := by
  intro c
  induction c with
  | zero => intro s hc ha _; exact ⟨s, Exec.loop_zero hc, ha, fun _ _ => rfl⟩
  | succ c ih =>
      intro s hc ha ht
      set s₁ := update s (b + 2) (s (b + 2) - 1) with hs₁
      obtain ⟨s₂, e₂, o₂, p₂⟩ := hg s₁
      have e₃ := exec_clear b s₂
      have e₄ := exec_transfer (b + 3) [b] (by simp) (update s₂ b 0)
      set s₄ := fun r => if r = b + 3 then 0 else
        update s₂ b 0 r + List.count r [b] * update s₂ b 0 (b + 3) with hs₄
      have e₅ := Exec.inc (b + 1) s₄
      have hκ₁ : ∀ i, s₁ (κ i) = s (κ i) := fun i => by
        have := hκ i; simp [s₁, update_of_ne (show κ i ≠ b + 2 by omega)]
      have hv : readVec s₁ (Fin.cons (b + 1) (Fin.cons b κ : Fin (n + 1) → ℕ)) =
          s (b + 1) ::ᵥ s b ::ᵥ tail := by
        rw [readVec_cons, readVec_cons, readVec_congr hκ₁, ht]
        simp [s₁]
      rw [hv, ha] at o₂
      have hpres : ∀ r < b, update s₄ (b + 1) (s₄ (b + 1) + 1) r = s r := by
        intro r hr
        simp only [update_apply, s₄, List.count_cons, List.count_nil, beq_iff_eq]
        rw [p₂ r (by omega) (by omega)]
        simp [s₁, update_apply]; split_ifs <;> omega
      obtain ⟨s', e', o', p'⟩ := ih (update s₄ (b + 1) (s₄ (b + 1) + 1))
        (by
          simp only [update_apply, s₄, List.count_cons, List.count_nil, beq_iff_eq]
          rw [p₂ (b + 2) (by omega) (by omega)]; simp [s₁]; omega)
        (by
          simp only [update_apply, s₄, List.count_cons, List.count_nil, beq_iff_eq]
          rw [p₂ (b + 1) (by omega) (by omega), o₂]; simp [s₁])
        (by
          rw [readVec_congr (fun i => hpres _ (hκ i)), ht])
      refine ⟨s', Exec.loop_succ (by omega) (Exec.seq (Exec.dec _ s) (Exec.seq e₂
        (Exec.seq e₃ (Exec.seq e₄ e₅)))) e', ?_, fun r hr => by rw [p' r hr, hpres r hr]⟩
      have hy : update s₄ (b + 1) (s₄ (b + 1) + 1) (b + 1) = s (b + 1) + 1 := by
        simp only [update_apply, s₄, List.count_cons, List.count_nil, beq_iff_eq]
        rw [p₂ (b + 1) (by omega) (by omega)]; simp [s₁]
      rw [o', hy, show s (b + 1) + 1 + c = s (b + 1) + (c + 1) by omega]

theorem computes_prec {n : ℕ} {f : List.Vector ℕ n → ℕ} {g : List.Vector ℕ (n + 2) → ℕ}
    (pf pg : Prog) (ι : Fin (n + 1) → ℕ) (o b : ℕ) (hι : ∀ i, ι i < b) (ho : o < b)
    (hf : Computes pf f (fun i => ι i.succ) b (b + 5))
    (hg : Computes pg g (Fin.cons (b + 1) (Fin.cons b (fun i => ι i.succ) : Fin (n + 1) → ℕ))
      (b + 3) (b + 5)) :
    Computes (precProg pf pg (ι 0) o b)
      (fun v => v.head.rec (f v.tail) fun y IH => g (y ::ᵥ IH ::ᵥ v.tail)) ι o b := by
  intro s
  set tail := readVec s (fun i => ι i.succ)
  obtain ⟨s₁, e₁, o₁, p₁⟩ := hf s
  have e₂ := exec_clear (b + 1) s₁
  have hx : ι 0 < b := hι 0
  have e₃ := exec_copy (x := ι 0) (o := b + 2) (t := b + 4) (by omega) (by omega) (by omega)
    (update s₁ (b + 1) 0)
  set s₃ := update (update (update s₁ (b + 1) 0) (b + 2) (update s₁ (b + 1) 0 (ι 0))) (b + 4) 0
  have hs₃ : ∀ r < b, s₃ r = s r := fun r hr => by
    simp [s₃, update_apply, show r ≠ b + 4 by omega, show r ≠ b + 2 by omega,
      show r ≠ b + 1 by omega, p₁ r (by omega) (by omega)]
  obtain ⟨s₄, e₄, o₄, p₄⟩ := computes_prec_loop (f := f) pg (fun i => ι i.succ) b
    (fun i => hι _) hg tail (s (ι 0)) s₃
    (by simp [s₃, update_apply, p₁ (ι 0) (by omega) (by omega), show ι 0 ≠ b + 1 by omega])
    (by simp [s₃, update_apply, o₁, tail])
    (readVec_congr fun i => hs₃ _ (hι _))
  have e₅ := exec_copy (x := b) (o := o) (t := b + 4) (by omega) (by omega) (by omega) s₄
  refine ⟨_, Exec.seq e₁ (Exec.seq e₂ (Exec.seq e₃ (Exec.seq e₄ e₅))), ?_, ?_⟩
  · simp only [update_apply, show o ≠ b + 4 by omega, ite_true, ite_false]
    rw [o₄]
    simp [s₃, update_apply, readVec, List.Vector.head_ofFn, List.Vector.tail_ofFn, tail]
  · intro r hr hro
    simp only [update_apply, show r ≠ b + 4 by omega, hro, if_false]
    rw [p₄ r hr, hs₃ r hr]

theorem computes_zero (ι : Fin 0 → ℕ) (o b : ℕ) : Computes (clear o) (fun _ => 0) ι o b :=
  fun s => ⟨_, exec_clear o s, by simp, fun r _ hro => by simp [update_of_ne hro]⟩

theorem computes_succ (ι : Fin 1 → ℕ) (o b : ℕ) (hι : ∀ i, ι i < b) (ho : o < b)
    (hιo : ∀ i, ι i ≠ o) :
    Computes (.seq (copy (ι 0) o b) (.inc o)) (fun v => v.head.succ) ι o b := by
  intro s
  obtain ⟨s₁, e₁, o₁, p₁⟩ := computes_copy 0 ι o b hι ho hιo s
  refine ⟨_, Exec.seq e₁ (Exec.inc o s₁), ?_, fun r hr hro => by simp [update_of_ne hro, p₁ r hr hro]⟩
  simp [o₁, readVec, List.Vector.head_ofFn]

/-- Every primitive recursive function (in Mathlib's `Nat.Primrec'` form) is computed by a
structured counter program, for any choice of input, output and scratch registers. -/
theorem exists_computes {n : ℕ} {f : List.Vector ℕ n → ℕ} (hf : Nat.Primrec' f) :
    ∀ (ι : Fin n → ℕ) (o b : ℕ), (∀ i, ι i < b) → o < b → (∀ i, ι i ≠ o) →
      ∃ p, Computes p f ι o b := by
  induction hf with
  | zero => exact fun ι o b _ _ _ => ⟨_, computes_zero ι o b⟩
  | succ => exact fun ι o b hι ho hιo => ⟨_, computes_succ ι o b hι ho hιo⟩
  | get i => exact fun ι o b hι ho hιo => ⟨_, computes_copy i ι o b hι ho hιo⟩
  | @comp m n f g _ _ ihf ihg =>
      intro ι o b hι ho _
      choose q hq using fun i : Fin n =>
        ihg i ι (b + i) (b + n) (fun j => by have := hι j; omega) (by omega)
          (fun j => by have := hι j; omega)
      obtain ⟨pf, hpf⟩ := ihf (fun i => b + i) o (b + n) (fun i => by omega) (by omega)
        (fun i => by omega)
      exact ⟨_, computes_comp g pf q ι o b hι ho hq hpf⟩
  | @prec n f g _ _ ihf ihg =>
      intro ι o b hι ho _
      obtain ⟨pf, hpf⟩ := ihf (fun i => ι i.succ) b (b + 5) (fun i => by have := hι i.succ; omega)
        (by omega) (fun i => by have := hι i.succ; omega)
      obtain ⟨pg, hpg⟩ := ihg (Fin.cons (b + 1) (Fin.cons b (fun i => ι i.succ) : Fin (n + 1) → ℕ))
        (b + 3) (b + 5)
        (fun i => by
          refine Fin.cases (by simp) (fun j => Fin.cases (by simp) (fun k => ?_) j) i
          simp; have := hι k.succ; omega)
        (by omega)
        (fun i => by
          refine Fin.cases (by simp) (fun j => Fin.cases (by simp) (fun k => ?_) j) i
          simp; have := hι k.succ; omega)
      exact ⟨_, computes_prec pf pg ι o b hι ho hpf hpg⟩

end Conway

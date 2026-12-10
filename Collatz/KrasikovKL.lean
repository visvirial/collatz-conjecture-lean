import Collatz.Kernel
import Collatz.KLDefs

/-!
# Krasikov–Lagarias difference inequalities without truncation

Krasikov and Lagarias (2003) bound the number of predecessors of `a` under the accelerated
Collatz map `T` (`n ↦ n/2`, `n ↦ (3n + 1)/2`) by a system of difference inequalities with weights
on the residues `m ≡ 2 (mod 3)` modulo `3^k`. A node `a ≡ 2 (mod 3)` has the children

* `4a` (always), with ratio `x / 4a = (x/a) / 4`;
* `2(2a - 1)/3` if `a ≡ 2 (mod 9)`, with `x / child ≥ (3/4) (x/a)`;
* `(2a - 1)/3` if `a ≡ 8 (mod 9)`, with `x / child ≥ (3/2) (x/a)`;

all `≡ 2 (mod 3)`. The class of a child modulo `3^k` is not known from that of `a`, only its
class modulo `3^(k-1)`, so its weight is bounded below by the least of the three lifts. This
gives the system `L^NT_k` of their paper (the "no truncation" form, used at level 18 by Mazur
(2026) with `native_decide`).

Here it is proved sound in the following form. Let `N = 3 * M2` and let `W i` (`i < N`) be
natural weights with the rows `klRow W M2 A B1 B3 Q i` true for all `i < N` (`KLCert`), and let

  `A / Q ≤ 4^(-u/v)`, `B1 / Q ≤ (3/4)^(u/v)`, `B3 / Q ≤ (3/2)^(u/v)`

(`KLCoef`, checked as integer inequalities). Writing `wt a = W ((a / 3) % N)` for the weight of
`a ≡ 2 (mod 3)` (the index of `a mod 9 M2`), every non-periodic `a ≡ 2 (mod 3)` with `a ≤ x` has

  `wt a * (x / a)^(u/v) ≤ K * #{n ≤ x | n reaches a}`

with `K = 4^(u/v) ∑ W i` (`kl_main_bound`). The proof is a strong induction on the number of
predecessors: the predecessor sets of `4a` and of the other child are disjoint subsets of that
of `a` that miss `a` itself (for this the predecessors are taken under the Collatz map `step`,
through which a predecessor of `a ≢ 1 (mod 3)` under `T` is also one under `step`). No
advanced-term elimination is needed. Applied to `a = 5` this gives at least `κ N^(u/v)` integers
`n ≤ N` that reach `1` (`card_reachesOne_ge_kl`).
-/

namespace Collatz.KL

open Finset

/-! ## Predecessor sets of an arbitrary map -/

section Tree

variable (f : ℕ → ℕ)

open Classical in
/-- The `n ≤ x` whose `f`-orbit hits `a`. -/
noncomputable def pre (a x : ℕ) : Finset ℕ := (range (x + 1)).filter (fun n => ∃ j, f^[j] n = a)

/-- `a` is not periodic under `f`. -/
def NotPer (a : ℕ) : Prop := ∀ j, 1 ≤ j → f^[j] a ≠ a

variable {f}

lemma mem_pre {a x n : ℕ} : n ∈ pre f a x ↔ n ≤ x ∧ ∃ j, f^[j] n = a := by
  classical
  simp [pre]

lemma pre_mono {c a x : ℕ} (i : ℕ) (h : f^[i] c = a) : pre f c x ⊆ pre f a x := by
  intro n hn
  rw [mem_pre] at hn ⊢
  obtain ⟨h1, j, hj⟩ := hn
  exact ⟨h1, i + j, by rw [Function.iterate_add_apply, hj, h]⟩

lemma self_mem_pre {a x : ℕ} (h : a ≤ x) : a ∈ pre f a x := mem_pre.2 ⟨h, 0, rfl⟩

lemma notPer_of_iterate {c a : ℕ} (i : ℕ) (h : f^[i] c = a) (ha : NotPer f a) : NotPer f c := by
  intro j hj hc
  apply ha j hj
  calc f^[j] a = f^[j] (f^[i] c) := by rw [h]
    _ = f^[i] (f^[j] c) := by
        rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm]
    _ = a := by rw [hc, h]

lemma not_mem_pre {c a x : ℕ} (i : ℕ) (hi : 1 ≤ i) (h : f^[i] c = a) (ha : NotPer f a) :
    a ∉ pre f c x := by
  intro hm
  obtain ⟨-, j, hj⟩ := mem_pre.1 hm
  apply ha (i + j) (by omega)
  rw [Function.iterate_add_apply, hj, h]

lemma card_pre_lt {c a x : ℕ} (i : ℕ) (hi : 1 ≤ i) (h : f^[i] c = a) (ha : NotPer f a)
    (hax : a ≤ x) : (pre f c x).card < (pre f a x).card :=
  card_lt_card ((ssubset_iff_of_subset (pre_mono i h)).2
    ⟨a, self_mem_pre hax, not_mem_pre i hi h ha⟩)

lemma pre_disjoint {u v p x : ℕ} (hu : f u = p) (hv : f v = p) (hne : u ≠ v) (hp : NotPer f p) :
    Disjoint (pre f u x) (pre f v x) := by
  rw [Finset.disjoint_left]
  intro n hn hn'
  obtain ⟨-, j, hj⟩ := mem_pre.1 hn
  obtain ⟨-, j', hj'⟩ := mem_pre.1 hn'
  have key : ∀ {u v j j' : ℕ}, f u = p → f v = p → u ≠ v → f^[j] n = u → f^[j'] n = v →
      j ≤ j' → False := by
    intro u v j j' hu hv hne hj hj' hle
    obtain ⟨k, rfl⟩ : ∃ k, j' = k + j := ⟨j' - j, by omega⟩
    rw [Function.iterate_add_apply, hj] at hj'
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact hne (by simpa using hj')
    · apply hp k hk
      calc f^[k] p = f^[k] (f u) := by rw [hu]
        _ = f (f^[k] u) := by rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
        _ = p := by rw [hj', hv]
  rcases le_total j j' with h | h
  · exact key hu hv hne hj hj' h
  · exact key hv hu (Ne.symm hne) hj' hj h

end Tree

/-! ## The children of a node `a ≡ 2 (mod 3)` under the Collatz map -/

section Children

lemma step_mul_four {a : ℕ} : step^[2] (4 * a) = a := by
  have h1 : step (4 * a) = 2 * a := by rw [step_even (by omega)]; omega
  have h2 : step (2 * a) = a := by rw [step_even (by omega)]; omega
  simp [h1, h2]

/-- With `a = 3q + 2`: `2q + 1 = (2a - 1)/3` reaches `a` in two steps. -/
lemma step_odd_child {a : ℕ} (ha : a % 3 = 2) : step (2 * (a / 3) + 1) = 2 * a := by
  rw [step_odd (by omega)]; omega

lemma step_odd_child2 {a : ℕ} (ha : a % 3 = 2) : step^[2] (2 * (a / 3) + 1) = a := by
  have h2 : step (2 * a) = a := by rw [step_even (by omega)]; omega
  simp [step_odd_child ha, h2]

/-- `4q + 2 = 2(2a - 1)/3` reaches `2q + 1` in one step. -/
lemma step_even_child (q : ℕ) : step (4 * q + 2) = 2 * q + 1 := by
  rw [step_even (by omega)]; omega

lemma step_even_child3 {a : ℕ} (ha : a % 3 = 2) : step^[3] (4 * (a / 3) + 2) = a := by
  rw [Function.iterate_succ_apply, step_even_child, step_odd_child2 ha]

/-- The predecessor sets of `4a` and of `(2a - 1)/3` are disjoint subsets of that of `a`. -/
lemma card_pre_children {a x : ℕ} (ha : a % 3 = 2) (hNP : NotPer step a) :
    (pre step (4 * a) x).card + (pre step (2 * (a / 3) + 1) x).card ≤ (pre step a x).card := by
  have h4 : step (4 * a) = 2 * a := by rw [step_even (by omega)]; omega
  have h2 : step^[1] (2 * a) = a := by
    show step (2 * a) = a
    rw [step_even (by omega)]; omega
  rw [← card_union_of_disjoint (pre_disjoint h4 (step_odd_child ha) (by omega)
    (notPer_of_iterate 1 h2 hNP))]
  exact card_le_card (union_subset (pre_mono 2 step_mul_four) (pre_mono 2 (step_odd_child2 ha)))

end Children

/-! ## Rows and coefficients -/

/-- The weight of a node `a ≡ 2 (mod 3)`: its index mod `9 M2` is `(a / 3) % (3 M2)`. -/
def wt (W : ℕ → ℕ) (M2 a : ℕ) : ℕ := W ((a / 3) % (3 * M2))

/-- Every row holds. -/
def KLCert (W : ℕ → ℕ) (M2 A B1 B3 Q : ℕ) : Prop := ∀ i < 3 * M2, klRow W M2 A B1 B3 Q i = true

/-- The coefficients: `A/Q ≤ 4^(-u/v)`, `B1/Q ≤ (3/4)^(u/v)`, `B3/Q ≤ (3/2)^(u/v)`. -/
def KLCoef (A B1 B3 Q u v : ℕ) : Prop :=
  A ^ v * 4 ^ u ≤ Q ^ v ∧ B1 ^ v * 4 ^ u ≤ Q ^ v * 3 ^ u ∧ B3 ^ v * 2 ^ u ≤ Q ^ v * 3 ^ u

lemma klRow_eq (W : ℕ → ℕ) (M2 A B1 B3 Q i : ℕ) : klRow W M2 A B1 B3 Q i =
    Nat.ble (Q * W i)
      (cond (i % 3 == 1) (A * W ((4 * i + 2) % (3 * M2)))
        (cond (i % 3 == 0)
          (A * W ((4 * i + 2) % (3 * M2)) + B1 * klAux W M2 ((4 * i + 2) % (3 * M2) / 3))
          (A * W ((4 * i + 2) % (3 * M2)) + B3 * klAux W M2 ((2 * i + 1) % (3 * M2) / 3)))) :=
  rfl

lemma klMin_eq (a b : ℕ) : klMin a b = min a b := by
  unfold klMin
  by_cases h : a ≤ b
  · rw [Nat.ble_eq_true_of_le h, Bool.cond_true, min_eq_left h]
  · rw [show Nat.ble a b = false from Bool.eq_false_iff.2 (fun h' => h (Nat.le_of_ble_eq_true h')),
      Bool.cond_false, min_eq_right (by omega)]

lemma klAux_le (W : ℕ → ℕ) {M2 : ℕ} (hM : 0 < M2) (z : ℕ) :
    klAux W M2 (z % (3 * M2) / 3) ≤ W (z / 3 % (3 * M2)) := by
  -- `z / 3 % (3 M2) = (z % (9 M2)) / 3`, and `z % (9 M2) = z % (3 M2) + 3 M2 j` with `j < 3`
  have e1 : z / 3 % (3 * M2) = z % (3 * (3 * M2)) / 3 := (Nat.mod_mul_right_div_self z 3 _).symm
  have hslt : z % (3 * (3 * M2)) < 3 * (3 * M2) := Nat.mod_lt _ (by omega)
  have e2 : z % (3 * M2) = z % (3 * (3 * M2)) % (3 * M2) :=
    (Nat.mod_mod_of_dvd z (Dvd.intro_left 3 rfl)).symm
  obtain ⟨j, hj, e3⟩ : ∃ j, j < 3 ∧
      z % (3 * (3 * M2)) = z % (3 * (3 * M2)) % (3 * M2) + 3 * M2 * j := by
    refine ⟨z % (3 * (3 * M2)) / (3 * M2), ?_, (Nat.mod_add_div _ _).symm⟩
    rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith
  rw [e1, e2]
  generalize z % (3 * (3 * M2)) = s at e3 hslt
  generalize hr : s % (3 * M2) = r at e3
  unfold klAux
  simp only [klMin_eq]
  interval_cases j
  · have : s / 3 = r / 3 := by omega
    rw [this]; exact min_le_left _ _
  · have : s / 3 = Nat.add (r / 3) M2 := by show _ = r / 3 + M2; omega
    rw [this]; exact (min_le_right _ _).trans (min_le_left _ _)
  · have : s / 3 = Nat.add (r / 3) (Nat.add M2 M2) := by show _ = r / 3 + (M2 + M2); omega
    rw [this]; exact (min_le_right _ _).trans (min_le_right _ _)

/-- `p / q ≤ (r / s)^(u/v)` from `p^v s^u ≤ q^v r^u`. -/
lemma div_le_rpow_of_pow {p q r s u v : ℕ} (hq : 0 < q) (hs : 0 < s) (hv : 0 < v)
    (h : p ^ v * s ^ u ≤ q ^ v * r ^ u) :
    (p : ℝ) / q ≤ ((r : ℝ) / s) ^ ((u : ℝ) / v) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hvR : (v : ℝ) ≠ 0 := by have : (0 : ℝ) < v := by exact_mod_cast hv
                               exact this.ne'
  have ht : (((r : ℝ) / s) ^ ((u : ℝ) / v)) ^ v = ((r : ℝ) / s) ^ u := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hvR,
      Real.rpow_natCast]
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) hv.ne', ht, div_pow, div_pow,
    div_le_div_iff₀ (by positivity) (by positivity), mul_comm (_ ^ u)]
  exact_mod_cast h

/-! ## The main bound -/

section Main

variable {W : ℕ → ℕ} {M2 A B1 B3 Q u v : ℕ}

/-- The constant of the main bound. -/
noncomputable def klBig (W : ℕ → ℕ) (M2 u v : ℕ) : ℝ :=
  (∑ i ∈ range (3 * M2), (W i : ℝ)) * (4 : ℝ) ^ ((u : ℝ) / v)

/-- One term: `B/Q ≤ ρ^ce` and `ρ X ≤ Y` give `(B/Q) w X^ce ≤ w Y^ce`. -/
lemma term_le {ce ρ X Y w c : ℝ} (hce : 0 ≤ ce) (hc : c ≤ ρ ^ ce) (hρ : 0 ≤ ρ) (hX : 0 ≤ X)
    (hXY : ρ * X ≤ Y) (hw : 0 ≤ w) : c * w * X ^ ce ≤ w * Y ^ ce := by
  have hpos : 0 ≤ w * X ^ ce := by positivity
  calc c * w * X ^ ce = c * (w * X ^ ce) := by ring
    _ ≤ ρ ^ ce * (w * X ^ ce) := mul_le_mul_of_nonneg_right hc hpos
    _ = w * (ρ * X) ^ ce := by rw [Real.mul_rpow hρ hX]; ring
    _ ≤ w * Y ^ ce := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hXY hce) hw

/-- **The main bound**, by strong induction on the number of predecessors. -/
theorem kl_main_bound (hM : 0 < M2) (hv : 0 < v) (hQ : 0 < Q) (hc : KLCert W M2 A B1 B3 Q)
    (hco : KLCoef A B1 B3 Q u v) (x : ℕ) :
    ∀ n a, (pre step a x).card = n → a ≤ x → a % 3 = 2 → NotPer step a →
      (wt W M2 a : ℝ) * ((x : ℝ) / a) ^ ((u : ℝ) / v) ≤
        klBig W M2 u v * (pre step a x).card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a hn hax ha hNP
  set ce : ℝ := (u : ℝ) / v with hce_def
  have hce : (0 : ℝ) ≤ ce := by positivity
  have hapos : (0 : ℝ) < a := by have : 0 < a := by omega
                                 exact_mod_cast this
  have hxa : (0 : ℝ) ≤ (x : ℝ) / a := by positivity
  have hBig : 0 ≤ klBig W M2 u v := by unfold klBig; positivity
  have hcard1 : (1 : ℝ) ≤ (pre step a x).card := by
    have : 1 ≤ (pre step a x).card := card_pos.2 ⟨a, self_mem_pre hax⟩
    exact_mod_cast this
  have hN : 0 < 3 * M2 := by omega
  by_cases hsmall : x < 4 * a
  · -- base case: `x / a < 4`
    have hW : (wt W M2 a : ℝ) ≤ ∑ i ∈ range (3 * M2), (W i : ℝ) :=
      single_le_sum (f := fun i => (W i : ℝ)) (fun _ _ => by positivity)
        (mem_range.2 (Nat.mod_lt _ hN))
    have hr : (x : ℝ) / a ≤ 4 := by
      rw [div_le_iff₀ hapos]
      have : (x : ℝ) < 4 * a := by exact_mod_cast hsmall
      linarith
    have hp : ((x : ℝ) / a) ^ ce ≤ (4 : ℝ) ^ ce := Real.rpow_le_rpow hxa hr hce
    calc (wt W M2 a : ℝ) * ((x : ℝ) / a) ^ ce
        ≤ (∑ i ∈ range (3 * M2), (W i : ℝ)) * (4 : ℝ) ^ ce :=
          mul_le_mul hW hp (by positivity) (by positivity)
      _ = klBig W M2 u v * 1 := by rw [klBig, mul_one]
      _ ≤ klBig W M2 u v * (pre step a x).card := mul_le_mul_of_nonneg_left hcard1 hBig
  · push Not at hsmall
    set q := a / 3 with hq
    set i := q % (3 * M2) with hi
    have hrow := hc i (Nat.mod_lt _ hN)
    rw [klRow_eq] at hrow
    have hi3 : i % 3 = q % 3 := Nat.mod_mod_of_dvd q (Dvd.intro M2 rfl)
    -- the indices of the children
    have hy : (4 * i + 2) % (3 * M2) = (4 * q + 2) % (3 * M2) :=
      (((Nat.mod_modEq q (3 * M2)).mul_left 4).add_right 2)
    have hy' : (2 * i + 1) % (3 * M2) = (2 * q + 1) % (3 * M2) :=
      (((Nat.mod_modEq q (3 * M2)).mul_left 2).add_right 1)
    have h4a : wt W M2 (4 * a) = W ((4 * i + 2) % (3 * M2)) := by
      rw [wt, hy, show 4 * a / 3 = 4 * q + 2 by omega]
    -- the child `4a`
    have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
    have h4NP : NotPer step (4 * a) := notPer_of_iterate 2 step_mul_four hNP
    have h4x : 4 * a ≤ x := hsmall
    have hlt4 := card_pre_lt (x := x) 2 (by norm_num) step_mul_four hNP hax
    have hIH4 := ih _ (hn ▸ hlt4) (4 * a) rfl h4x (by omega) h4NP
    have hA : (A : ℝ) / Q ≤ ((1 : ℕ) / ((4 : ℕ) : ℝ)) ^ ce :=
      div_le_rpow_of_pow hQ (by norm_num) hv (by simpa using hco.1)
    have hT4 : (A : ℝ) / Q * (wt W M2 (4 * a)) * ((x : ℝ) / a) ^ ce ≤
        klBig W M2 u v * (pre step (4 * a) x).card := by
      refine le_trans (term_le (Y := (x : ℝ) / ((4 * a : ℕ) : ℝ)) hce hA (by positivity) hxa ?_
        (by positivity)) hIH4
      apply le_of_eq
      push_cast
      field_simp
    have hxaR : (0 : ℝ) ≤ x := by positivity
    rcases (by omega : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2) with hr | hr | hr
    · -- `a ≡ 2 (mod 9)`: the child `4q + 2 = 2 (2a - 1)/3`
      have hr' : i % 3 = 0 := by omega
      simp only [hr', beq_self_eq_true, show ((0 : ℕ) == 1) = false from rfl, Bool.cond_true,
        Bool.cond_false, Nat.ble_eq] at hrow
      set c := 4 * q + 2 with hc_def
      have h3 : step^[3] c = a := step_even_child3 ha
      have hcNP : NotPer step c := notPer_of_iterate 3 h3 hNP
      have hcx : c ≤ x := by omega
      have hltc := card_pre_lt (x := x) 3 (by norm_num) h3 hNP hax
      have hIHc := ih _ (hn ▸ hltc) c rfl hcx (by omega) hcNP
      have hcpos : (0 : ℝ) < c := by have : 0 < c := by omega
                                     exact_mod_cast this
      have hB : (B1 : ℝ) / Q ≤ ((3 : ℕ) / ((4 : ℕ) : ℝ)) ^ ce :=
        div_le_rpow_of_pow hQ (by norm_num) hv hco.2.1
      have haux : (klAux W M2 ((4 * i + 2) % (3 * M2) / 3) : ℝ) ≤ wt W M2 c := by
        rw [hy, wt, show c / 3 = (4 * q + 2) / 3 from rfl]
        exact_mod_cast klAux_le W hM _
      have hTc : (B1 : ℝ) / Q * (klAux W M2 ((4 * i + 2) % (3 * M2) / 3)) *
          ((x : ℝ) / a) ^ ce ≤ klBig W M2 u v * (pre step c x).card := by
        refine le_trans ?_ hIHc
        refine le_trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left haux (by positivity)) (by positivity)) ?_
        refine term_le hce hB (by positivity) hxa ?_ (by positivity)
        push_cast
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hcpos]
        have : (3 : ℝ) * c ≤ 4 * a := by
          have : 3 * c ≤ 4 * a := by omega
          exact_mod_cast this
        nlinarith
      have hrowR : (Q : ℝ) * W i ≤ A * W ((4 * i + 2) % (3 * M2)) +
          B1 * klAux W M2 ((4 * i + 2) % (3 * M2) / 3) := by exact_mod_cast hrow
      have hwi : (wt W M2 a : ℝ) ≤ (A : ℝ) / Q * (wt W M2 (4 * a)) +
          (B1 : ℝ) / Q * (klAux W M2 ((4 * i + 2) % (3 * M2) / 3)) := by
        rw [h4a, show wt W M2 a = W i from rfl, div_mul_eq_mul_div, div_mul_eq_mul_div,
          ← add_div, le_div_iff₀ hQR]
        linarith
      have hsub : (pre step c x).card ≤ (pre step (2 * q + 1) x).card :=
        card_le_card (pre_mono 1 (by simpa using step_even_child q))
      have hsum : ((pre step (4 * a) x).card : ℝ) + (pre step c x).card ≤ (pre step a x).card := by
        have := card_pre_children (x := x) ha hNP
        rw [← hq] at this
        exact_mod_cast (by omega : (pre step (4 * a) x).card + (pre step c x).card ≤
          (pre step a x).card)
      calc (wt W M2 a : ℝ) * ((x : ℝ) / a) ^ ce
          ≤ ((A : ℝ) / Q * (wt W M2 (4 * a)) +
              (B1 : ℝ) / Q * (klAux W M2 ((4 * i + 2) % (3 * M2) / 3))) * ((x : ℝ) / a) ^ ce :=
            mul_le_mul_of_nonneg_right hwi (by positivity)
        _ = (A : ℝ) / Q * (wt W M2 (4 * a)) * ((x : ℝ) / a) ^ ce +
              (B1 : ℝ) / Q * (klAux W M2 ((4 * i + 2) % (3 * M2) / 3)) * ((x : ℝ) / a) ^ ce := by
            ring
        _ ≤ klBig W M2 u v * (pre step (4 * a) x).card + klBig W M2 u v * (pre step c x).card :=
            add_le_add hT4 hTc
        _ ≤ klBig W M2 u v * (pre step a x).card := by
            rw [← mul_add]; exact mul_le_mul_of_nonneg_left hsum hBig
    · -- `a ≡ 5 (mod 9)`: only the child `4a`
      have hr' : i % 3 = 1 := by omega
      simp only [hr', beq_self_eq_true, Bool.cond_true, Nat.ble_eq] at hrow
      have hrowR : (Q : ℝ) * W i ≤ A * W ((4 * i + 2) % (3 * M2)) := by exact_mod_cast hrow
      have hwi : (wt W M2 a : ℝ) ≤ (A : ℝ) / Q * (wt W M2 (4 * a)) := by
        rw [h4a, show wt W M2 a = W i from rfl, div_mul_eq_mul_div, le_div_iff₀ hQR]
        linarith
      have hle : ((pre step (4 * a) x).card : ℝ) ≤ (pre step a x).card := by
        exact_mod_cast hlt4.le
      calc (wt W M2 a : ℝ) * ((x : ℝ) / a) ^ ce
          ≤ (A : ℝ) / Q * (wt W M2 (4 * a)) * ((x : ℝ) / a) ^ ce :=
            mul_le_mul_of_nonneg_right hwi (by positivity)
        _ ≤ klBig W M2 u v * (pre step (4 * a) x).card := hT4
        _ ≤ klBig W M2 u v * (pre step a x).card := mul_le_mul_of_nonneg_left hle hBig
    · -- `a ≡ 8 (mod 9)`: the child `2q + 1 = (2a - 1)/3`
      have hr' : i % 3 = 2 := by omega
      simp only [hr', show ((2 : ℕ) == 1) = false from rfl, show ((2 : ℕ) == 0) = false from rfl,
        Bool.cond_false, Nat.ble_eq] at hrow
      set c := 2 * q + 1 with hc_def
      have h2 : step^[2] c = a := step_odd_child2 ha
      have hcNP : NotPer step c := notPer_of_iterate 2 h2 hNP
      have hcx : c ≤ x := by omega
      have hltc := card_pre_lt (x := x) 2 (by norm_num) h2 hNP hax
      have hIHc := ih _ (hn ▸ hltc) c rfl hcx (by omega) hcNP
      have hcpos : (0 : ℝ) < c := by have : 0 < c := by omega
                                     exact_mod_cast this
      have hB : (B3 : ℝ) / Q ≤ ((3 : ℕ) / ((2 : ℕ) : ℝ)) ^ ce :=
        div_le_rpow_of_pow hQ (by norm_num) hv hco.2.2
      have haux : (klAux W M2 ((2 * i + 1) % (3 * M2) / 3) : ℝ) ≤ wt W M2 c := by
        rw [hy', wt]
        exact_mod_cast klAux_le W hM _
      have hTc : (B3 : ℝ) / Q * (klAux W M2 ((2 * i + 1) % (3 * M2) / 3)) *
          ((x : ℝ) / a) ^ ce ≤ klBig W M2 u v * (pre step c x).card := by
        refine le_trans ?_ hIHc
        refine le_trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left haux (by positivity)) (by positivity)) ?_
        refine term_le hce hB (by positivity) hxa ?_ (by positivity)
        push_cast
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hcpos]
        have : (3 : ℝ) * c ≤ 2 * a := by
          have : 3 * c ≤ 2 * a := by omega
          exact_mod_cast this
        nlinarith
      have hrowR : (Q : ℝ) * W i ≤ A * W ((4 * i + 2) % (3 * M2)) +
          B3 * klAux W M2 ((2 * i + 1) % (3 * M2) / 3) := by exact_mod_cast hrow
      have hwi : (wt W M2 a : ℝ) ≤ (A : ℝ) / Q * (wt W M2 (4 * a)) +
          (B3 : ℝ) / Q * (klAux W M2 ((2 * i + 1) % (3 * M2) / 3)) := by
        rw [h4a, show wt W M2 a = W i from rfl, div_mul_eq_mul_div, div_mul_eq_mul_div,
          ← add_div, le_div_iff₀ hQR]
        linarith
      have hsum : ((pre step (4 * a) x).card : ℝ) + (pre step c x).card ≤ (pre step a x).card := by
        exact_mod_cast card_pre_children (x := x) ha hNP
      calc (wt W M2 a : ℝ) * ((x : ℝ) / a) ^ ce
          ≤ ((A : ℝ) / Q * (wt W M2 (4 * a)) +
              (B3 : ℝ) / Q * (klAux W M2 ((2 * i + 1) % (3 * M2) / 3))) * ((x : ℝ) / a) ^ ce :=
            mul_le_mul_of_nonneg_right hwi (by positivity)
        _ = (A : ℝ) / Q * (wt W M2 (4 * a)) * ((x : ℝ) / a) ^ ce +
              (B3 : ℝ) / Q * (klAux W M2 ((2 * i + 1) % (3 * M2) / 3)) * ((x : ℝ) / a) ^ ce := by
            ring
        _ ≤ klBig W M2 u v * (pre step (4 * a) x).card + klBig W M2 u v * (pre step c x).card :=
            add_le_add hT4 hTc
        _ ≤ klBig W M2 u v * (pre step a x).card := by
            rw [← mul_add]; exact mul_le_mul_of_nonneg_left hsum hBig

/-! ## The node `5` -/

lemma step_iterate_sixteen (j : ℕ) : step^[j] 16 ∈ ({16, 8, 4, 2, 1} : Finset ℕ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    simp only [mem_insert, mem_singleton] at ih ⊢
    rcases ih with h | h | h | h | h <;> rw [h] <;> decide

lemma notPer_five : NotPer step 5 := by
  intro j hj h
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [Function.iterate_succ_apply, show step 5 = 16 by decide] at h
  have := step_iterate_sixteen k
  rw [h] at this
  simp at this

lemma reachesOne_of_pre_five {n x : ℕ} (h : n ∈ pre step 5 x) : ReachesOne n := by
  obtain ⟨-, j, hj⟩ := mem_pre.1 h
  exact ⟨5 + j, by rw [Function.iterate_add_apply, hj]; decide⟩

open Classical in
/-- **Krasikov–Lagarias bound from a certificate of the difference system**: at least
`κ N^(u/v)` integers `n ≤ N` reach `1`. -/
theorem card_reachesOne_ge_kl (hM : 0 < M2) (hv : 0 < v) (hQ : 0 < Q)
    (hc : KLCert W M2 A B1 B3 Q) (hco : KLCoef A B1 B3 Q u v) (h5 : 0 < W (1 % (3 * M2))) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ N : ℕ, 5 ≤ N →
      κ * (N : ℝ) ^ ((u : ℝ) / v) ≤ (((range (N + 1)).filter ReachesOne).card : ℝ) := by
  set ce : ℝ := (u : ℝ) / v with hce_def
  have hw5 : wt W M2 5 = W (1 % (3 * M2)) := rfl
  have h5R : (0 : ℝ) < W (1 % (3 * M2)) := by exact_mod_cast h5
  have hK : 0 < klBig W M2 u v := by
    unfold klBig
    have : (W (1 % (3 * M2)) : ℝ) ≤ ∑ i ∈ range (3 * M2), (W i : ℝ) :=
      single_le_sum (f := fun i => (W i : ℝ)) (fun _ _ => by positivity)
        (mem_range.2 (Nat.mod_lt _ (by omega)))
    have : (0 : ℝ) < ∑ i ∈ range (3 * M2), (W i : ℝ) := by linarith
    positivity
  have h5pos : (0 : ℝ) < (5 : ℝ) ^ ce := by positivity
  refine ⟨(W (1 % (3 * M2)) : ℝ) / (klBig W M2 u v * (5 : ℝ) ^ ce), by positivity,
    fun N hN => ?_⟩
  have hmain := kl_main_bound hM hv hQ hc hco N _ 5 rfl hN (by norm_num) notPer_five
  rw [hw5] at hmain
  have hsub : pre step 5 N ⊆ (range (N + 1)).filter ReachesOne := by
    intro n hn
    simp only [mem_filter, mem_range]
    exact ⟨by have := (mem_pre.1 hn).1; omega, reachesOne_of_pre_five hn⟩
  have hcard : ((pre step 5 N).card : ℝ) ≤ (((range (N + 1)).filter ReachesOne).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  have e : ((N : ℝ) / (5 : ℕ)) ^ ce = (N : ℝ) ^ ce / (5 : ℝ) ^ ce := by
    rw [Real.div_rpow (by positivity) (by norm_num)]; norm_num
  rw [e] at hmain
  calc (W (1 % (3 * M2)) : ℝ) / (klBig W M2 u v * (5 : ℝ) ^ ce) * (N : ℝ) ^ ce
      = ((W (1 % (3 * M2)) : ℝ) * ((N : ℝ) ^ ce / (5 : ℝ) ^ ce)) / klBig W M2 u v := by
        field_simp
    _ ≤ (klBig W M2 u v * (pre step 5 N).card) / klBig W M2 u v :=
        div_le_div_of_nonneg_right hmain hK.le
    _ = (pre step 5 N).card := by field_simp
    _ ≤ _ := hcard

/-- `KLCert` from the checks of the pieces. -/
lemma klCert_of_kall {W : ℕ → ℕ} {M2 A B1 B3 Q : ℕ}
    (h : kallFrom (klRow W M2 A B1 B3 Q) 0 (3 * M2) = true) : KLCert W M2 A B1 B3 Q := by
  intro i hi
  have := klAllFrom_spec h i (Nat.zero_le _) (by omega)
  exact this

end Main

end Collatz.KL

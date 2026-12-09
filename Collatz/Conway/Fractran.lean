import Collatz.Conway.GenCollatz
import Collatz.Conway.Machine

/-!
# Counter machines as generalized Collatz maps (Conway's FRACTRAN encoding)

Fix a counter program `P` of length `L` using only registers `< R`. With `pr k` the `k`-th
prime, a configuration `(q, regs)` with `q ≤ L` is encoded as

  `enc (q, regs) = pr (R + q) * ∏_{r < R} pr r ^ regs r`.

Let `M = ∏_{k < R + L + 1} pr k`. The residue `n % M` determines which of these primes divide
`n`, hence the state and which registers are nonzero, so one step of the machine is a map
`n ↦ a (n % M) * n` with rational coefficients. The halting state `L` is divided out, so the
halting configuration with all registers zero is sent to `1`, and `1` is a fixed point.
-/

namespace Conway

open Function

namespace Fractran

/-- The `k`-th prime (`pr 0 = 2`). -/
noncomputable abbrev pr (k : ℕ) : ℕ := Nat.nth Nat.Prime k

theorem pr_prime (k : ℕ) : (pr k).Prime := Nat.prime_nth_prime k

theorem pr_injective : Injective pr := Nat.nth_injective Nat.infinite_setOfPred_prime

theorem pr_pos (k : ℕ) : 0 < pr k := (pr_prime k).pos

theorem pr_dvd_pr {i j : ℕ} : pr i ∣ pr j ↔ i = j :=
  (Nat.prime_dvd_prime_iff_eq (pr_prime i) (pr_prime j)).trans pr_injective.eq_iff

/-- The register part of an encoding. -/
noncomputable def regPart (R : ℕ) (s : ℕ → ℕ) : ℕ := ∏ r ∈ Finset.range R, pr r ^ s r

/-- Encoding of a configuration. -/
noncomputable def enc (R : ℕ) (c : Cfg) : ℕ := pr (R + c.pc) * regPart R c.regs

theorem regPart_pos (R : ℕ) (s : ℕ → ℕ) : 0 < regPart R s :=
  Finset.prod_pos fun r _ => pow_pos (pr_pos r) _

theorem regPart_congr {R : ℕ} {s s' : ℕ → ℕ} (h : ∀ r < R, s r = s' r) :
    regPart R s = regPart R s' :=
  Finset.prod_congr rfl fun r hr => by rw [h r (Finset.mem_range.1 hr)]

theorem pr_dvd_regPart_iff {R k : ℕ} (s : ℕ → ℕ) :
    pr k ∣ regPart R s ↔ k < R ∧ s k ≠ 0 := by
  rw [regPart, Prime.dvd_finsetProd_iff (pr_prime k).prime]
  constructor
  · rintro ⟨r, hr, h⟩
    have h' := (pr_prime k).dvd_of_dvd_pow h
    rw [pr_dvd_pr] at h'
    subst h'
    refine ⟨Finset.mem_range.1 hr, fun h0 => ?_⟩
    rw [h0, pow_zero] at h
    exact (pr_prime k).one_lt.ne' (Nat.dvd_one.1 h)
  · rintro ⟨hk, h0⟩
    exact ⟨k, Finset.mem_range.2 hk, dvd_pow_self _ h0⟩

theorem state_dvd_enc_iff {R q : ℕ} (c : Cfg) : pr (R + q) ∣ enc R c ↔ q = c.pc := by
  rw [enc, (Nat.Prime.prime (pr_prime _)).dvd_mul, pr_dvd_pr, pr_dvd_regPart_iff]
  omega

theorem reg_dvd_enc_iff {R r : ℕ} (hr : r < R) (c : Cfg) : pr r ∣ enc R c ↔ c.regs r ≠ 0 := by
  rw [enc, (Nat.Prime.prime (pr_prime _)).dvd_mul, pr_dvd_pr, pr_dvd_regPart_iff]
  omega

theorem regPart_update {R r : ℕ} (hr : r < R) (s : ℕ → ℕ) (v : ℕ) :
    regPart R (update s r v) * pr r ^ s r = regPart R s * pr r ^ v := by
  have hmem : r ∈ Finset.range R := Finset.mem_range.2 hr
  have h1 : regPart R (update s r v) = pr r ^ v * ∏ x ∈ Finset.range R \ {r}, pr x ^ s x := by
    rw [regPart, ← Finset.prod_update_of_mem hmem (fun x => pr x ^ s x)]
    refine Finset.prod_congr rfl fun x _ => ?_
    by_cases hx : x = r
    · subst hx; simp
    · simp [update_of_ne hx]
  have h2 : regPart R s = pr r ^ s r * ∏ x ∈ Finset.range R \ {r}, pr x ^ s x := by
    rw [regPart, ← Finset.mul_prod_erase _ _ hmem, Finset.sdiff_singleton_eq_erase]
  rw [h1, h2]; ring

/-- The modulus. -/
noncomputable def modulus (R L : ℕ) : ℕ := ∏ k ∈ Finset.range (R + L + 1), pr k

theorem modulus_pos (R L : ℕ) : 0 < modulus R L := Finset.prod_pos fun k _ => pr_pos k

theorem pr_dvd_modulus {R L k : ℕ} (hk : k < R + L + 1) : pr k ∣ modulus R L :=
  Finset.dvd_prod_of_mem _ (Finset.mem_range.2 hk)

theorem one_lt_modulus (R L : ℕ) : 1 < modulus R L :=
  lt_of_lt_of_le (pr_prime 0).one_lt
    (Nat.le_of_dvd (modulus_pos R L) (pr_dvd_modulus (by omega)))

open Classical in
/-- The state read off a residue: the least `q ≤ L` with `pr (R + q) ∣ i`. -/
noncomputable def stateOf (R L i : ℕ) : Option ℕ :=
  if h : ∃ q, q ≤ L ∧ pr (R + q) ∣ i then some (Nat.find h) else none

theorem stateOf_spec {R L i q : ℕ} (h : stateOf R L i = some q) : q ≤ L ∧ pr (R + q) ∣ i := by
  unfold stateOf at h
  split_ifs at h with h'
  · cases h; exact Nat.find_spec h'

theorem stateOf_eq {R L i q : ℕ} (hq : q ≤ L) (hd : pr (R + q) ∣ i)
    (huniq : ∀ q', q' ≤ L → pr (R + q') ∣ i → q' = q) : stateOf R L i = some q := by
  have h : ∃ q, q ≤ L ∧ pr (R + q) ∣ i := ⟨q, hq, hd⟩
  unfold stateOf
  rw [dite_eq_left h]
  exact congrArg some (huniq _ (Nat.find_spec h).1 (Nat.find_spec h).2)

theorem stateOf_one (R L : ℕ) : stateOf R L 1 = none := by
  unfold stateOf
  rw [dite_eq_right]
  rintro ⟨q, _, h⟩
  exact (pr_prime _).one_lt.ne' (Nat.dvd_one.1 h)

/-- The multiplier for residue `i`. -/
noncomputable def coef (P : List Instr) (R i : ℕ) : ℚ :=
  match stateOf R P.length i with
  | none => 1
  | some q =>
    match P[q]? with
    | none => 1 / pr (R + q)
    | some (.inc r j) => (pr r * pr (R + j) : ℚ) / pr (R + q)
    | some (.dec r jnz jz) =>
        if r < R ∧ pr r ∣ i then (pr (R + jnz) : ℚ) / (pr (R + q) * pr r)
        else (pr (R + jz) : ℚ) / pr (R + q)
    | some (.goto j) => (pr (R + j) : ℚ) / pr (R + q)

theorem cast_div_mul {n d k : ℕ} (hd : d ∣ n) (hd0 : 0 < d) :
    ((n / d * k : ℕ) : ℚ) = k / d * n := by
  rw [Nat.cast_mul, Nat.cast_div hd (by exact_mod_cast hd0.ne')]
  ring

theorem coef_integral (P : List Instr) (R n : ℕ) :
    ∃ m : ℕ, (m : ℚ) = coef P R (n % modulus R P.length) * n + 0 := by
  rw [add_zero]
  unfold coef
  rcases hs : stateOf R P.length (n % modulus R P.length) with _ | q
  · exact ⟨n, by simp⟩
  · obtain ⟨hqL, hqd⟩ := stateOf_spec hs
    have hqn : pr (R + q) ∣ n := (Nat.dvd_mod_iff (pr_dvd_modulus (by omega))).1 hqd
    have hq0 := pr_pos (R + q)
    simp only
    rcases P[q]? with _ | (⟨r, j⟩ | ⟨r, jnz, jz⟩ | j)
    · exact ⟨n / pr (R + q) * 1, by rw [cast_div_mul hqn hq0]; simp⟩
    · exact ⟨n / pr (R + q) * (pr r * pr (R + j)), by rw [cast_div_mul hqn hq0]; push_cast; ring⟩
    · dsimp only
      split_ifs with h
      · obtain ⟨hr, hrd⟩ := h
        have hrn : pr r ∣ n := (Nat.dvd_mod_iff (pr_dvd_modulus (by omega))).1 hrd
        have hcop : Nat.Coprime (pr (R + q)) (pr r) :=
          (Nat.coprime_primes (pr_prime _) (pr_prime _)).2 (fun h => by
            have := pr_injective h; omega)
        have hmn := hcop.mul_dvd_of_dvd_of_dvd hqn hrn
        exact ⟨n / (pr (R + q) * pr r) * pr (R + jnz), by
          rw [cast_div_mul hmn (Nat.mul_pos hq0 (pr_pos r))]; push_cast; ring⟩
      · exact ⟨n / pr (R + q) * pr (R + jz), by rw [cast_div_mul hqn hq0]⟩
    · exact ⟨n / pr (R + q) * pr (R + j), by rw [cast_div_mul hqn hq0]⟩

/-- The generalized Collatz map simulating `P` (registers `< R`). -/
noncomputable def toGen (P : List Instr) (R : ℕ) : GenCollatz where
  p := modulus R P.length
  p_pos := modulus_pos R P.length
  a := coef P R
  b := fun _ => 0
  integral := coef_integral P R

/-- All registers mentioned by an instruction are `< R`. -/
def regLt (R : ℕ) : Instr → Prop
  | .inc r _ => r < R
  | .dec r _ _ => r < R
  | .goto _ => True

theorem stateOf_enc {R : ℕ} (P : List Instr) {c : Cfg} (hc : c.pc ≤ P.length) :
    stateOf R P.length (enc R c % modulus R P.length) = some c.pc := by
  refine stateOf_eq hc ?_ ?_
  · rw [Nat.dvd_mod_iff (pr_dvd_modulus (by omega)), state_dvd_enc_iff]
  · intro q' hq' h
    rwa [Nat.dvd_mod_iff (pr_dvd_modulus (by omega)), state_dvd_enc_iff] at h

/-- One machine step is one application of the map. -/
theorem toGen_enc {P : List Instr} {R : ℕ} (hwf : ∀ i ∈ P, regLt R i) {c : Cfg}
    (hc : c.pc < P.length) : toGen P R (enc R c) = enc R (step P c) := by
  apply GenCollatz.apply_eq
  show _ = coef P R (_ % modulus R P.length) * _ + 0
  rw [add_zero]
  unfold coef
  rw [stateOf_enc P hc.le]
  simp only
  have hget : P[c.pc]? = some P[c.pc] := List.getElem?_eq_getElem hc
  have hw := hwf _ (List.getElem_mem hc)
  have hq0 : (pr (R + c.pc) : ℚ) ≠ 0 := by exact_mod_cast (pr_pos _).ne'
  rw [hget, step, hget]
  obtain ⟨pc, s⟩ := c
  simp only at hget hw hq0 ⊢
  generalize P[pc] = ins at hw ⊢
  rcases ins with ⟨r, j⟩ | ⟨r, jnz, jz⟩ | j
  · simp only [regLt] at hw
    have hu := regPart_update hw s (s r + 1)
    have hu' : regPart R (update s r (s r + 1)) = regPart R s * pr r := by
      refine Nat.eq_of_mul_eq_mul_right (pow_pos (pr_pos r) (s r)) ?_
      rw [hu, pow_succ]; ring
    simp only [Instr.exec, enc, hu']
    push_cast
    field_simp
  · simp only [regLt] at hw
    have hdvd : pr r ∣ enc R ⟨pc, s⟩ % modulus R P.length ↔ s r ≠ 0 := by
      rw [Nat.dvd_mod_iff (pr_dvd_modulus (by omega)), reg_dvd_enc_iff hw]
    by_cases h0 : s r = 0
    · simp only [Instr.exec, h0, ite_true]
      rw [ite_eq_right (by rw [hdvd]; tauto)]
      simp only [enc]; push_cast; field_simp
    · have hu := regPart_update hw s (s r - 1)
      have hu' : regPart R s = regPart R (update s r (s r - 1)) * pr r := by
        refine Nat.eq_of_mul_eq_mul_right (pow_pos (pr_pos r) (s r - 1)) ?_
        rw [← hu, mul_assoc, ← pow_succ', show s r - 1 + 1 = s r by omega]
      have hr0 : (pr r : ℚ) ≠ 0 := by exact_mod_cast (pr_pos _).ne'
      simp only [Instr.exec, h0, ite_false]
      rw [ite_eq_left ⟨hw, hdvd.2 h0⟩]
      simp only [enc]
      rw [hu']
      push_cast
      field_simp
  · simp [Instr.exec, enc]; field_simp

theorem toGen_one (P : List Instr) (R : ℕ) : toGen P R 1 = 1 := by
  apply GenCollatz.apply_eq
  show _ = coef P R (_ % modulus R P.length) * _ + 0
  rw [Nat.mod_eq_of_lt (one_lt_modulus R P.length)]
  simp [coef, stateOf_one]

/-- The halting configuration with all registers `< R` zero is sent to `1`. -/
theorem toGen_halt (P : List Instr) (R : ℕ) {s : ℕ → ℕ} (hs : ∀ r < R, s r = 0) :
    toGen P R (enc R ⟨P.length, s⟩) = 1 := by
  apply GenCollatz.apply_eq
  show _ = coef P R (_ % modulus R P.length) * _ + 0
  unfold coef
  rw [stateOf_enc P le_rfl]
  have hreg : regPart R s = 1 := by
    rw [regPart]; exact Finset.prod_eq_one fun r hr => by rw [hs r (Finset.mem_range.1 hr), pow_zero]
  have hq0 : (pr (R + P.length) : ℚ) ≠ 0 := by exact_mod_cast (pr_pos _).ne'
  simp [enc, hreg, hq0]

theorem enc_ne_one (R : ℕ) (c : Cfg) : enc R c ≠ 1 := by
  intro h
  have := (state_dvd_enc_iff (R := R) (q := c.pc) c).2 rfl
  rw [h] at this
  exact (pr_prime _).one_lt.ne' (Nat.dvd_one.1 this)

theorem toGen_iterate {P : List Instr} {R : ℕ} (hwf : ∀ i ∈ P, regLt R i) :
    ∀ (k : ℕ) (c : Cfg), (∀ j < k, ((step P)^[j] c).pc < P.length) →
      (toGen P R)^[k] (enc R c) = enc R ((step P)^[k] c)
  | 0, _, _ => rfl
  | k + 1, c, h => by
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        show (toGen P R) (enc R c) = _ from toGen_enc hwf (h 0 (by omega))]
      exact toGen_iterate hwf k _ fun j hj => by
        rw [← Function.iterate_succ_apply]; exact h (j + 1) (by omega)

/-- Configurations with `pc` outside the program are fixed by `step`. -/
theorem step_of_ge {P : List Instr} {c : Cfg} (h : P.length ≤ c.pc) : step P c = c := by
  simp [step, List.getElem?_eq_none h]

theorem iterate_of_ge {P : List Instr} {c : Cfg} (h : P.length ≤ c.pc) (k : ℕ) :
    (step P)^[k] c = c :=
  Function.iterate_fixed (step_of_ge h) k

/-- If the run reaches a configuration inside the program, every earlier configuration of the
run was inside the program too. -/
theorem pc_lt_of_iterate {P : List Instr} {c : Cfg} {k : ℕ}
    (hk : ((step P)^[k] c).pc < P.length) : ∀ j < k, ((step P)^[j] c).pc < P.length := by
  intro j hj
  by_contra hge
  have := iterate_of_ge (not_lt.1 hge) (k - j)
  rw [← Function.iterate_add_apply, show k - j + j = k by omega] at this
  rw [this] at hk
  exact hge hk

theorem toGen_reaches {P : List Instr} {R : ℕ} (hwf : ∀ i ∈ P, regLt R i) {c : Cfg} {k : ℕ}
    (hk : ((step P)^[k] c).pc < P.length) :
    (toGen P R)^[k] (enc R c) = enc R ((step P)^[k] c) :=
  toGen_iterate hwf k c (pc_lt_of_iterate hk)

/-- If the machine halts (reaches `pc = length`), the map reaches the encoding of the halting
configuration. -/
theorem toGen_reaches_halt {P : List Instr} {R : ℕ} (hwf : ∀ i ∈ P, regLt R i) {c : Cfg}
    {s : ℕ → ℕ} (h : Reaches P c ⟨P.length, s⟩) :
    ∃ k, (toGen P R)^[k] (enc R c) = enc R ⟨P.length, s⟩ := by
  classical
  obtain ⟨k, hk⟩ := h
  have hex : ∃ k, P.length ≤ ((step P)^[k] c).pc := ⟨k, by rw [hk]⟩
  let k₀ := Nat.find hex
  have hk₀ : P.length ≤ ((step P)^[k₀] c).pc := Nat.find_spec hex
  have hlt : ∀ j < k₀, ((step P)^[j] c).pc < P.length := fun j hj =>
    not_le.1 (Nat.find_min hex hj)
  have hle : k₀ ≤ k := Nat.find_min' hex (by rw [hk])
  have heq : (step P)^[k₀] c = ⟨P.length, s⟩ := by
    have := iterate_of_ge hk₀ (k - k₀)
    rw [← Function.iterate_add_apply, show k - k₀ + k₀ = k by omega, hk] at this
    exact this.symm
  exact ⟨k₀, by rw [toGen_iterate hwf k₀ c hlt, heq]⟩

end Fractran

end Conway

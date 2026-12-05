module

public import Collatz.LongStopAL
public import Collatz.LSA.V2

@[expose] public section


/-!
# Soundness of the version 2 kernel search (`Collatz/LSA/V2.lean`)

`Collatz.LSA.V2.chunk P Q F r0 js Ts = true` gives `Covered P Q r M` for the class
`(r, M) = cls r0 3 js`, exactly as `Collatz.LSA.chunk_sound` does for version 1, so the assembly
(`covered_split`, `units_of_covered`, `long_stopping_AL`) is shared. As for version 1, the hints
(bands `Ts`, fuel `F`) only steer the search: any values give a sound check.
-/

namespace Collatz.LSA.V2


/-- The entry `(x, p, d)` of the class `(r, M)`: the node `x` with step `3p` reaches the class
along a path of length `k` with `w` odd steps, `d = P k - Q w`. -/
def EntOK (P Q r M x p d : ℕ) : Prop :=
  ∃ k w, d + Q * w = P * k ∧ Good r M x (3 * p) k w

/-- All entries of a frontier are valid. -/
def ELOK (P Q r M : ℕ) : EL → Prop
  | .nil => True
  | .cons x p d t => EntOK P Q r M x p d ∧ ELOK P Q r M t

/-- The meaning of a search result: `none` = closed (covered), `some l` = valid entries. -/
def ResOK (P Q r M : ℕ) : Option EL → Prop
  | none => Covered P Q r M
  | some l => ELOK P Q r M l

lemma chain_sound (P Q T r M : ℕ) : ∀ fuel y p e b acc, ELOK P Q r M acc → Q < e →
    y % 9 = (if b then 2 else 8) →
    (∃ k w, e + Q * w = P * (k + 1) ∧ Good r M y (9 * p) k w) →
    ELOK P Q r M (chain P Q T fuel y p e b acc)
  | 0, _, _, _, _, _, hacc, _, _, _ => hacc
  | fuel + 1, y, p, e, b, acc, hacc, hQe, hy, ⟨k, w, hd, hg⟩ => by
    have hy9 : y % 9 = 2 ∨ y % 9 = 8 := by cases b <;> simp_all
    have ho := good_odd hg hy9
    -- the new entry
    have hnew : ELOK P Q r M (EL.cons ((2 * y - 1) / 3) (2 * p) (e - Q) acc) := by
      refine ⟨⟨k + 1, w + 1, ?_, ho.1⟩, hacc⟩
      rw [Nat.mul_add, Nat.mul_add] at *; omega
    show ELOK P Q r M (Bool.rec (motive := fun _ => EL) acc
      (chain P Q T fuel (y <<< (Bool.rec (motive := fun _ => Nat) 4 2 b))
        (p <<< (Bool.rec (motive := fun _ => Nat) 4 2 b))
        (e + (Bool.rec (motive := fun _ => Nat) (4 * P) (2 * P) b))
        (Bool.rec (motive := fun _ => Bool) true false b)
        (EL.cons ((2 * y - 1) / 3) (2 * p) (e - Q) acc))
      (Nat.ble e (Q + T)))
    cases Nat.ble e (Q + T)
    · exact hacc
    · -- the next node with an odd move: `4 y` from `y ≡ 2`, `16 y` from `y ≡ 8`
      have key : ∀ g, Good r M (y <<< g) (9 * (p <<< g)) (k + g) w := fun g => by
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, show 9 * (p * 2 ^ g) = 9 * p * 2 ^ g by ring]
        exact good_pow hg g
      cases b
      · apply chain_sound P Q T r M fuel _ _ _ _ _ hnew (by omega)
        · simp only [Nat.shiftLeft_eq]; simp at hy ⊢; omega
        · refine ⟨k + 4, w, ?_, key 4⟩
          show e + 4 * P + Q * w = P * (k + 4 + 1)
          rw [Nat.mul_add, Nat.mul_add] at *; omega
      · apply chain_sound P Q T r M fuel _ _ _ _ _ hnew (by omega)
        · simp only [Nat.shiftLeft_eq]; simp at hy ⊢; omega
        · refine ⟨k + 2, w, ?_, key 2⟩
          show e + 2 * P + Q * w = P * (k + 2 + 1)
          rw [Nat.mul_add, Nat.mul_add] at *; omega

lemma start1_sound (P Q T F r M y p e : ℕ) (b : Bool) (acc : EL) (hacc : ELOK P Q r M acc)
    (hy : y % 9 = (if b then 2 else 8))
    (h : ∃ k w, e + Q * w = P * (k + 1) ∧ Good r M y (9 * p) k w) :
    ResOK P Q r M (start1 P Q T F y p e b acc) := by
  obtain ⟨k, w, hd, hg⟩ := h
  have hy9 : y % 9 = 2 ∨ y % 9 = 8 := by cases b <;> simp_all
  have ho := good_odd hg hy9
  show ResOK P Q r M (Bool.rec (motive := fun _ => Option EL) (some (chain P Q T F y p e b acc)) none
    (Nat.ble e Q))
  cases hc : Nat.ble e Q
  · have hc' : Q < e := by
      by_contra h'; rw [Nat.ble_eq_true_of_le (by omega)] at hc; exact absurd hc (by simp)
    exact chain_sound P Q T r M F y p e b acc hacc hc' hy ⟨k, w, hd, hg⟩
  · have hc' : e ≤ Q := Nat.le_of_ble_eq_true hc
    intro a ha
    refine ⟨(2 * y - 1) / 3 + 3 * (2 * p) * (a / M), k + 1, by omega, ?_, ho.2 _, ?_⟩
    · rw [(ho.1 (a / M)).1, ← ha, Nat.mod_add_div]
    · rw [(ho.1 (a / M)).2, Nat.mul_add, Nat.mul_add]; rw [Nat.mul_add] at hd; omega

lemma start_sound (P Q T F r M z p d : ℕ) (acc : EL) (hacc : ELOK P Q r M acc)
    (h : ∃ k w, d + Q * w = P * k ∧ Good r M z (9 * p) k w) :
    ResOK P Q r M (start P Q T F z p d acc) := by
  obtain ⟨k, w, hd, hg⟩ := h
  unfold start
  generalize Nat.mod (Nat.shiftRight 51460 (Nat.mul 2 (Nat.mod z 9))) 4 = i
  have hg' : Good r M (z <<< i) (9 * (p <<< i)) (k + i) w := by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, show 9 * (p * 2 ^ i) = 9 * p * 2 ^ i by ring]
    exact good_pow hg i
  have hd' : d + P + i * P + Q * w = P * (k + i + 1) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm i P]; omega
  show ResOK P Q r M (Bool.rec (motive := fun _ => Option EL)
    (Bool.rec (motive := fun _ => Option EL) (some acc)
      (start1 P Q T F (z <<< i) (p <<< i) (d + P + i * P) false acc) (Nat.beq ((z <<< i) % 9) 8))
    (start1 P Q T F (z <<< i) (p <<< i) (d + P + i * P) true acc) (Nat.beq ((z <<< i) % 9) 2))
  cases h2 : Nat.beq ((z <<< i) % 9) 2
  · cases h8 : Nat.beq ((z <<< i) % 9) 8
    · exact hacc
    · exact start1_sound P Q T F r M _ _ _ false acc hacc (by simpa using Nat.eq_of_beq_eq_true h8)
        ⟨k + i, w, hd', hg'⟩
  · exact start1_sound P Q T F r M _ _ _ true acc hacc (by simpa using Nat.eq_of_beq_eq_true h2)
      ⟨k + i, w, hd', hg'⟩

lemma lift_ok {P Q r M j x p d : ℕ} (h : EntOK P Q r M x p d) :
    ∃ k w, d + Q * w = P * k ∧ Good (r + j * M) (3 * M) (x + 3 * j * p) (9 * p) k w := by
  obtain ⟨k, w, hd, hg⟩ := h
  refine ⟨k, w, hd, fun t => ?_⟩
  have := hg (j + 3 * t)
  rw [show x + 3 * p * (j + 3 * t) = x + 3 * j * p + 9 * p * t by ring,
    show r + M * (j + 3 * t) = r + j * M + 3 * M * t by ring] at this
  exact this

lemma ext_sound (P Q T F j r M : ℕ) (f : EL) (hf : ELOK P Q r M f) :
    ResOK P Q (r + j * M) (3 * M) (ext P Q T F j f) := by
  unfold ext
  suffices H : ∀ (f acc : EL), ELOK P Q r M f → ELOK P Q (r + j * M) (3 * M) acc →
      ResOK P Q (r + j * M) (3 * M)
        (EL.rec (motive := fun _ => EL → Option EL) (fun acc => some acc)
          (fun x p d _ ih acc => Option.rec (motive := fun _ => Option EL) none ih
            (start P Q T F (Nat.add x (Nat.mul (Nat.mul 3 j) p)) p d acc)) f acc)
    from H f EL.nil hf trivial
  intro f
  induction f with
  | nil => intro acc _ hacc; exact hacc
  | cons x p d f ih =>
    intro acc hf hacc
    have hn := start_sound P Q T F (r + j * M) (3 * M) (x + 3 * j * p) p d acc hacc (lift_ok hf.1)
    show ResOK P Q (r + j * M) (3 * M) (Option.rec (motive := fun _ => Option EL) none _
      (start P Q T F (x + 3 * j * p) p d acc))
    revert hn
    cases start P Q T F (x + 3 * j * p) p d acc with
    | none => intro hn; exact hn
    | some acc' => intro hn; exact ih acc' hf.2 hn

lemma covered_of_res {P Q T F j r M : ℕ} {f : EL} {C : EL → Bool} (hf : ELOK P Q r M f)
    (ih : ∀ g, ELOK P Q (r + j * M) (3 * M) g → C g = true → Covered P Q (r + j * M) (3 * M))
    (h : child P Q T F j f C = true) :
    Covered P Q (r + j * M) (3 * M) := by
  have hr := ext_sound P Q T F j r M f hf
  unfold child at h
  revert hr h
  cases ext P Q T F j f with
  | none => intro _ hr; exact hr
  | some g => intro h hr; exact ih g hr h

lemma cover_sound (P Q F : ℕ) : ∀ (Ts : List ℕ) (r M : ℕ) (f : EL), ELOK P Q r M f →
    cover P Q F Ts f = true → Covered P Q r M := by
  intro Ts
  induction Ts with
  | nil => intro r M f _ h; exact absurd h (by simp [cover])
  | cons T Ts ih =>
    intro r M f hf h
    cases f with
    | nil => exact absurd h (by simp [cover])
    | cons x p d t =>
      have e : cover P Q F (T :: Ts) (EL.cons x p d t) =
          Bool.rec (motive := fun _ => Bool) false
            (Bool.rec (motive := fun _ => Bool) false
              (child P Q T F 2 (EL.cons x p d t) (cover P Q F Ts))
              (child P Q T F 1 (EL.cons x p d t) (cover P Q F Ts)))
            (child P Q T F 0 (EL.cons x p d t) (cover P Q F Ts)) := rfl
      rw [e] at h
      revert h
      cases h0 : child P Q T F 0 (EL.cons x p d t) (cover P Q F Ts)
      · intro h; exact absurd h (by simp)
      cases h1 : child P Q T F 1 (EL.cons x p d t) (cover P Q F Ts)
      · intro h; exact absurd h (by simp)
      intro h2
      have c0 := covered_of_res (j := 0) hf (fun g hg hc => ih _ _ g hg hc) h0
      have c1 := covered_of_res (j := 1) hf (fun g hg hc => ih _ _ g hg hc) h1
      have c2 := covered_of_res (j := 2) hf (fun g hg hc => ih _ _ g hg hc) h2
      simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at c0 c1
      exact covered_split c0 c1 c2

lemma desc_sound (P Q F : ℕ) : ∀ (js Ts : List ℕ) (r M : ℕ) (f : EL), r < M →
    (∀ j ∈ js, j < 3) → ELOK P Q r M f → desc P Q F js Ts f = true →
    Covered P Q (cls r M js).1 (cls r M js).2 := by
  intro js
  induction js with
  | nil => intro Ts r M f _ _ hf h; exact cover_sound P Q F Ts r M f hf h
  | cons j js ih =>
    intro Ts r M f hr hj hf h
    have hj3 := hj j (List.mem_cons_self ..)
    have hr' : r + j * M < 3 * M := by nlinarith
    have hjs : ∀ i ∈ js, i < 3 := fun i hi => hj i (List.mem_cons_of_mem _ hi)
    cases Ts with
    | nil => exact absurd h (by simp [desc])
    | cons T Ts =>
      have e : desc P Q F (j :: js) (T :: Ts) f = child P Q T F j f (desc P Q F js Ts) := rfl
      rw [e] at h
      have hres := ext_sound P Q T F j r M f hf
      show Covered P Q (cls (r + j * M) (3 * M) js).1 (cls (r + j * M) (3 * M) js).2
      unfold child at h
      revert h hres
      cases ext P Q T F j f with
      | none => intro _ hres; exact covered_sub js _ _ hr' hjs hres
      | some g => intro h hres; exact ih Ts _ _ g hr' hjs hres h

/-- **Soundness of a version 2 chunk.** -/
theorem chunk_sound {P Q F r0 : ℕ} {js Ts : List ℕ} (hr0 : r0 = 1 ∨ r0 = 2) (hjs : ∀ j ∈ js, j < 3)
    (h : chunk P Q F r0 js Ts = true) : Covered P Q (cls r0 3 js).1 (cls r0 3 js).2 := by
  apply desc_sound P Q F js Ts r0 3 _ (by omega) hjs _ h
  refine ⟨⟨0, 0, by simp, fun t => ?_⟩, trivial⟩
  simp [oddCount]

/-- `chunk_sound` with the digit condition as a `Bool` (provable by `rfl`), for generated files. -/
theorem chunk_sound' {P Q F r0 : ℕ} {js Ts : List ℕ} (hr0 : r0 = 1 ∨ r0 = 2)
    (hjs : js.all (fun j => Nat.blt j 3) = true) (h : chunk P Q F r0 js Ts = true) :
    Covered P Q (cls r0 3 js).1 (cls r0 3 js).2 :=
  chunk_sound hr0 (fun j hj => by simpa [Nat.blt_eq] using List.all_eq_true.mp hjs j hj) h

/-! A small check (ratio `2/5`, as `Collatz.LSA.long_stopping_AL_25`) through version 2. -/

theorem ex25_1 : chunk 2 5 64 1 [] [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,
    15,15,15,15,15,15,15,15,15,15] = true := by decide +kernel
theorem ex25_2 : chunk 2 5 64 2 [] [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,
    15,15,15,15,15,15,15,15,15,15] = true := by decide +kernel

theorem long_stopping_AL2_25 (N : ℕ) : ∃ n L, N ≤ L ∧ 1 ≤ n ∧ kstepT^[L + 2] n = 1 ∧
    (∀ i < L + 2, kstepT^[i] n ≠ 1) ∧
    (5 : ℕ) * Real.log n - 2 * (2 : ℕ) * Real.log 3 ≤
      ((5 : ℕ) * Real.log 2 - (2 : ℕ) * Real.log 3) * (L + 2 : ℕ) :=
  long_stopping_AL (units_of_covered (chunk_sound' (Or.inl rfl) rfl ex25_1)
    (chunk_sound' (Or.inr rfl) rfl ex25_2)) N

end Collatz.LSA.V2

/--
info: 'Collatz.LSA.V2.long_stopping_AL2_25' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Collatz.LSA.V2.long_stopping_AL2_25

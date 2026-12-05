module

public import Collatz.LongStopAL4
public import Collatz.LSA.V5

@[expose] public section


/-!
# Soundness of the version 5 kernel check (`Collatz/LSA/V5.lean`)

`Collatz.LSA.V5.chunk P Q r0 js n = true` gives `Covered P Q r M` for the class
`(r, M) = cls r0 3 js` for every certificate stream `n`, as the checks of versions 1 to 3 do,
and `chunkR`/`Ok` give `Covered P Q r (3^m)` as `V4.chunkR_sound`/`V4.ok_sound` do, so the
assembly (`covered_split`, `units_of_covered`, `long_stopping_AL`) is shared.

The check is written in continuation-passing style, so every soundness statement says what a
`true` result implies about the continuation that produced it: a chain (`chainS_sound`) ends in
its continuation `k` with a valid frontier; an edge (`ext_sound`) ends in `kc` with the child
covered, or in `ko` with a valid frontier of the child; a cover tree (`cover_sound`) covers its
class and ends in its continuation. The facts about single entries (`V2.EntOK`, `good_odd`,
`good_pow`, `V2.lift_ok`) are those of version 2.
-/

namespace Collatz.LSA.V5

open Collatz.LSA.V2 (EL ELOK EntOK)

lemma chainS_succ (P Q fuel y p e : ℕ) (b : Bool) (s : ℕ) (acc : EL) (k : ℕ → EL → Bool) :
    chainS P Q (fuel + 1) y p e b s acc k =
      Bool.rec (motive := fun _ => Bool)
        (chainS P Q fuel (y <<< (Bool.rec (motive := fun _ => ℕ) 4 2 b))
          (p <<< (Bool.rec (motive := fun _ => ℕ) 4 2 b))
          (e + (Bool.rec (motive := fun _ => ℕ) (4 * P) (2 * P) b))
          (Bool.rec (motive := fun _ => Bool) true false b)
          (s >>> 2)
          (Bool.rec (motive := fun _ => EL) acc
            (EL.cons ((2 * y - 1) / 3) (2 * p) (e - Q) acc) (Nat.beq (s &&& 1) 1))
          k)
        (k (s >>> 2)
          (Bool.rec (motive := fun _ => EL) acc
            (EL.cons ((2 * y - 1) / 3) (2 * p) (e - Q) acc) (Nat.beq (s &&& 1) 1)))
        (Nat.beq (s &&& 2) 0) := rfl

/-- A chain ends in its continuation with a valid frontier. -/
lemma chainS_sound (P Q r M : ℕ) (k : ℕ → EL → Bool) : ∀ fuel y p e b s acc,
    ELOK P Q r M acc → Q < e → y % 9 = (if b then 2 else 8) →
    (∃ k w, e + Q * w = P * (k + 1) ∧ Good r M y (9 * p) k w) →
    chainS P Q fuel y p e b s acc k = true → ∃ s' acc', ELOK P Q r M acc' ∧ k s' acc' = true
  | 0, _, _, _, _, s, acc, hacc, _, _, _, h => ⟨s, acc, hacc, h⟩
  | fuel + 1, y, p, e, b, s, acc, hacc, hQe, hy, ⟨kk, w, hd, hg⟩, h => by
    have hy9 : y % 9 = 2 ∨ y % 9 = 8 := by cases b <;> simp_all
    have ho := good_odd hg hy9
    -- the odd child of this node, taken or not
    have hacc' : ELOK P Q r M (Bool.rec (motive := fun _ => EL) acc
        (EL.cons ((2 * y - 1) / 3) (2 * p) (e - Q) acc) (Nat.beq (s &&& 1) 1)) := by
      cases Nat.beq (s &&& 1) 1
      · exact hacc
      · refine ⟨⟨kk + 1, w + 1, ?_, ho.1⟩, hacc⟩
        rw [Nat.mul_add, Nat.mul_add] at *; omega
    rw [chainS_succ] at h
    revert h hacc'
    generalize (Bool.rec (motive := fun _ => EL) acc
        (EL.cons ((2 * y - 1) / 3) (2 * p) (e - Q) acc) (Nat.beq (s &&& 1) 1)) = acc'
    intro h hacc'
    revert h
    cases Nat.beq (s &&& 2) 0
    · -- the next node with an odd move: `4 y` from `y ≡ 2`, `16 y` from `y ≡ 8`
      intro h
      have key : ∀ g, Good r M (y <<< g) (9 * (p <<< g)) (kk + g) w := fun g => by
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, show 9 * (p * 2 ^ g) = 9 * p * 2 ^ g by ring]
        exact good_pow hg g
      cases b
      · refine chainS_sound P Q r M k fuel _ _ _ _ _ _ hacc' (by show Q < e + 4 * P; omega) ?_ ?_ h
        · simp only [Nat.shiftLeft_eq]; simp at hy ⊢; omega
        · refine ⟨kk + 4, w, ?_, key 4⟩
          show e + 4 * P + Q * w = P * (kk + 4 + 1)
          rw [Nat.mul_add, Nat.mul_add] at *; omega
      · refine chainS_sound P Q r M k fuel _ _ _ _ _ _ hacc' (by show Q < e + 2 * P; omega) ?_ ?_ h
        · simp only [Nat.shiftLeft_eq]; simp at hy ⊢; omega
        · refine ⟨kk + 2, w, ?_, key 2⟩
          show e + 2 * P + Q * w = P * (kk + 2 + 1)
          rw [Nat.mul_add, Nat.mul_add] at *; omega
    · exact fun h => ⟨_, _, hacc', h⟩

/-- The result of processing one entry: the edge closed (and the class is covered), or the check
goes on with a valid frontier. -/
def Res (P Q r M : ℕ) (k : ℕ → EL → Bool) (kc : ℕ → Bool) : Prop :=
  (∃ s', kc s' = true ∧ Covered P Q r M) ∨ ∃ s' acc', ELOK P Q r M acc' ∧ k s' acc' = true

lemma start1_sound (P Q r M y p e : ℕ) (b : Bool) (s : ℕ) (acc : EL) (k : ℕ → EL → Bool)
    (kc : ℕ → Bool) (hacc : ELOK P Q r M acc) (hy : y % 9 = (if b then 2 else 8))
    (h : ∃ k w, e + Q * w = P * (k + 1) ∧ Good r M y (9 * p) k w)
    (H : start1 P Q y p e b s acc k kc = true) : Res P Q r M k kc := by
  obtain ⟨kk, w, hd, hg⟩ := h
  have hy9 : y % 9 = 2 ∨ y % 9 = 8 := by cases b <;> simp_all
  have ho := good_odd hg hy9
  change Bool.rec (motive := fun _ => Bool) (chainS P Q 64 y p e b s acc k) (kc s)
    (Nat.ble e Q) = true at H
  revert H
  cases hc : Nat.ble e Q
  · intro H
    have hc' : Q < e := by
      by_contra h'; rw [Nat.ble_eq_true_of_le (by omega)] at hc; exact absurd hc (by simp)
    exact Or.inr (chainS_sound P Q r M k 64 y p e b s acc hacc hc' hy ⟨kk, w, hd, hg⟩ H)
  · intro H
    have hc' : e ≤ Q := Nat.le_of_ble_eq_true hc
    refine Or.inl ⟨s, H, fun a ha => ?_⟩
    refine ⟨(2 * y - 1) / 3 + 3 * (2 * p) * (a / M), kk + 1, by omega, ?_, ho.2 _, ?_⟩
    · rw [(ho.1 (a / M)).1, ← ha, Nat.mod_add_div]
    · rw [(ho.1 (a / M)).2, Nat.mul_add, Nat.mul_add]; rw [Nat.mul_add] at hd; omega

lemma start_sound (P Q r M z p d s : ℕ) (acc : EL) (k : ℕ → EL → Bool) (kc : ℕ → Bool)
    (hacc : ELOK P Q r M acc) (h : ∃ k w, d + Q * w = P * k ∧ Good r M z (9 * p) k w)
    (H : start P Q z p d s acc k kc = true) : Res P Q r M k kc := by
  obtain ⟨kk, w, hd, hg⟩ := h
  unfold start startI startY at H
  revert H
  generalize Nat.mod (Nat.shiftRight 51460 (Nat.mul 2 (Nat.mod z 9))) 4 = i
  have hg' : Good r M (z <<< i) (9 * (p <<< i)) (kk + i) w := by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, show 9 * (p * 2 ^ i) = 9 * p * 2 ^ i by ring]
    exact good_pow hg i
  have hd' : d + P + i * P + Q * w = P * (kk + i + 1) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm i P]; omega
  change Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (k s acc)
        (start1 P Q (z <<< i) (p <<< i) (d + P + i * P) false s acc k kc)
        (Nat.beq ((z <<< i) % 9) 8))
      (start1 P Q (z <<< i) (p <<< i) (d + P + i * P) true s acc k kc)
      (Nat.beq ((z <<< i) % 9) 2) = true → Res P Q r M k kc
  cases h2 : Nat.beq ((z <<< i) % 9) 2
  · cases h8 : Nat.beq ((z <<< i) % 9) 8
    · exact fun H => Or.inr ⟨s, acc, hacc, H⟩
    · exact start1_sound P Q r M _ _ _ false s acc k kc hacc
        (by simpa using Nat.eq_of_beq_eq_true h8) ⟨kk + i, w, hd', hg'⟩
  · exact start1_sound P Q r M _ _ _ true s acc k kc hacc
      (by simpa using Nat.eq_of_beq_eq_true h2) ⟨kk + i, w, hd', hg'⟩

/-- **An edge**: it ends in `kc` with the child class covered, or in `ko` with a valid frontier
of the child. -/
lemma ext_sound (P Q j r M : ℕ) (f : EL) (s : ℕ) (kc : ℕ → Bool) (ko : ℕ → EL → Bool)
    (hf : ELOK P Q r M f) (h : ext P Q j f s kc ko = true) :
    (∃ s', kc s' = true ∧ Covered P Q (r + j * M) (3 * M)) ∨
      ∃ s' g, ELOK P Q (r + j * M) (3 * M) g ∧ ko s' g = true := by
  unfold ext at h
  suffices H : ∀ (f : EL) (s : ℕ) (acc : EL), ELOK P Q r M f →
      ELOK P Q (r + j * M) (3 * M) acc →
      EL.rec (motive := fun _ => ℕ → EL → Bool)
        (fun s acc => ko s acc)
        (fun x p d _ ih s acc =>
          Bool.rec (motive := fun _ => Bool) (ih (Nat.shiftRight s 1) acc)
            (Bool.rec (motive := fun _ => Bool) (ko (Nat.shiftRight s 2) acc)
              (start P Q (Nat.add x (Nat.mul (Nat.mul 3 j) p)) p d (Nat.shiftRight s 2) acc ih kc)
              (Nat.beq (Nat.land s 2) 2))
            (Nat.beq (Nat.land s 1) 1)) f s acc = true →
      (∃ s', kc s' = true ∧ Covered P Q (r + j * M) (3 * M)) ∨
        ∃ s' g, ELOK P Q (r + j * M) (3 * M) g ∧ ko s' g = true
    from H f s EL.nil hf trivial h
  intro f
  induction f with
  | nil => intro s acc _ hacc h; exact Or.inr ⟨s, acc, hacc, h⟩
  | cons x p d t ih =>
    intro s acc hf hacc h
    change Bool.rec (motive := fun _ => Bool) _
      (Bool.rec (motive := fun _ => Bool) _
        (start P Q (x + 3 * j * p) p d (s >>> 2) acc _ kc) (Nat.beq (s &&& 2) 2))
      (Nat.beq (s &&& 1) 1) = true at h
    revert h
    cases Nat.beq (s &&& 1) 1
    · exact ih _ acc hf.2 hacc
    cases Nat.beq (s &&& 2) 2
    · exact fun h => Or.inr ⟨_, acc, hacc, h⟩
    intro h
    rcases start_sound P Q (r + j * M) (3 * M) (x + 3 * j * p) p d _ acc _ kc hacc
        (V2.lift_ok hf.1) h with hc | ⟨s', acc', hacc', h'⟩
    · exact Or.inl hc
    · exact ih s' acc' hf.2 hacc' h'

lemma cover_succ (P Q fuel : ℕ) (f : EL) (s : ℕ) (k : ℕ → Bool) :
    cover P Q (fuel + 1) f s k =
      let C2 := fun s => ext P Q 2 f s k (fun s' g => cover P Q fuel g s' k)
      let C1 := fun s => ext P Q 1 f s C2 (fun s' g => cover P Q fuel g s' C2)
      Bool.rec (motive := fun _ => Bool) false
        (ext P Q 0 f (s >>> 1) C1 (fun s' g => cover P Q fuel g s' C1))
        (Nat.beq (s &&& 1) 1) := rfl

/-- **A cover tree** covers its class and ends in its continuation. -/
lemma cover_sound (P Q : ℕ) : ∀ (fuel r M : ℕ) (f : EL) (s : ℕ) (k : ℕ → Bool),
    ELOK P Q r M f → cover P Q fuel f s k = true → Covered P Q r M ∧ ∃ s', k s' = true
  | 0, _, _, _, _, _, _, h => absurd h Bool.false_ne_true
  | fuel + 1, r, M, f, s, k, hf, h => by
    -- one child: closed by its edge, or covered by its tree; then the continuation `C`
    have step : ∀ (j s : ℕ) (C : ℕ → Bool),
        ext P Q j f s C (fun s' g => cover P Q fuel g s' C) = true →
        Covered P Q (r + j * M) (3 * M) ∧ ∃ s', C s' = true := by
      intro j s C h
      rcases ext_sound P Q j r M f s _ _ hf h with ⟨s', hC, hc⟩ | ⟨s', g, hg, hcov⟩
      · exact ⟨hc, s', hC⟩
      · exact cover_sound P Q fuel _ _ g s' C hg hcov
    rw [cover_succ] at h
    revert h
    cases Nat.beq (s &&& 1) 1
    · exact fun h => absurd h Bool.false_ne_true
    intro h
    obtain ⟨c0, s1, h1⟩ := step 0 _ _ h
    obtain ⟨c1, s2, h2⟩ := step 1 _ _ h1
    obtain ⟨c2, s3, h3⟩ := step 2 _ _ h2
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at c0 c1
    exact ⟨covered_split c0 c1 c2, s3, h3⟩

lemma desc_sound (P Q : ℕ) : ∀ (js : List ℕ) (r M : ℕ) (f : EL) (s : ℕ), r < M →
    (∀ j ∈ js, j < 3) → ELOK P Q r M f → desc P Q js f s = true →
    Covered P Q (cls r M js).1 (cls r M js).2 := by
  intro js
  induction js with
  | nil => intro r M f s _ _ hf h; exact (cover_sound P Q 64 r M f s _ hf h).1
  | cons j js ih =>
    intro r M f s hr hj hf h
    have hj3 := hj j (List.mem_cons_self ..)
    have hr' : r + j * M < 3 * M := by nlinarith
    have hjs : ∀ i ∈ js, i < 3 := fun i hi => hj i (List.mem_cons_of_mem _ hi)
    change ext P Q j f s (fun _ => true) (fun s' g => desc P Q js g s') = true at h
    show Covered P Q (cls (r + j * M) (3 * M) js).1 (cls (r + j * M) (3 * M) js).2
    rcases ext_sound P Q j r M f s _ _ hf h with ⟨_, _, hc⟩ | ⟨s', g, hg, h'⟩
    · exact covered_sub js _ _ hr' hjs hc
    · exact ih _ _ g s' hr' hjs hg h'

/-- **Soundness of a version 5 chunk**, for every certificate stream. -/
theorem chunk_sound {P Q r0 : ℕ} {js : List ℕ} {n : ℕ} (hr0 : r0 = 1 ∨ r0 = 2)
    (hjs : ∀ j ∈ js, j < 3) (h : chunk P Q r0 js n = true) :
    Covered P Q (cls r0 3 js).1 (cls r0 3 js).2 := by
  apply desc_sound P Q js r0 3 _ n (by omega) hjs _ h
  refine ⟨⟨0, 0, by simp, fun t => ?_⟩, trivial⟩
  simp [oddCount]

/-- **Soundness of a version 5 leaf** (`chunkR`), for every certificate stream. -/
theorem chunkR_sound {P Q r m : ℕ} (h : ∃ n, chunkR P Q r m n = true) :
    Covered P Q r (Nat.pow 3 m) := by
  obtain ⟨n, h⟩ := h
  unfold chunkR at h
  revert h
  cases hb : Nat.blt r (Nat.pow 3 m)
  · exact fun h => absurd h Bool.false_ne_true
  cases h3 : Nat.beq (Nat.mod r 3) 0
  case true => exact fun h => absurd h Bool.false_ne_true
  intro hc
  change chunk P Q (r % 3) (V4.dg (m - 1) (r / 3)) n = true at hc
  have hr : r < 3 ^ m := Nat.blt_eq.mp hb
  have h3' : r % 3 ≠ 0 := Nat.ne_of_beq_eq_false h3
  have hcov := chunk_sound (by omega) (V4.dg_lt _ _) hc
  rw [V4.cls_dg] at hcov
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by
    rcases m with _ | m
    · simp at hr; omega
    · omega⟩
  simp only [Nat.add_sub_cancel] at hcov
  have e : r % 3 + 3 * (r / 3 % 3 ^ k) = r := by
    have : r / 3 < 3 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num), ← Nat.pow_succ]; exact hr
    rw [Nat.mod_eq_of_lt this]; omega
  have e' : 3 * 3 ^ k = Nat.pow 3 (k + 1) := (Nat.pow_succ' ..).symm
  rw [e, e'] at hcov
  exact hcov

/-- **Soundness of a generated chunk theorem** (`Ok P Q r m`, the form used by the assembly). -/
theorem ok_sound {P Q r m : ℕ} (h : Ok P Q r m) : Covered P Q r (Nat.pow 3 m) :=
  chunkR_sound h

/-! A small check (ratio `2/5`, the leaves `1 mod 3` and `2 mod 3` with the bands of
`Collatz.LSA.V3.ex25_1`; streams printed by `al_cert 2 5 2 x7`, `scripts/al_cert.c`), and
must-fail cases: a flipped bit, a stream checked against the wrong class, the class `0 mod 3` and
`r ≥ 3^m`. -/

theorem exR25_1 : Ok 2 5 1 1 := ok_intro
    0x631bee3fb577df772bbbf777dbd5cfeeee57cee7b5cfb5dce3dabbb7abbffef5dd7775dddcaeee1c7dfbd775c00efed5dcdeaee37aeefaeef8c5dc3bd73bb9ddd7df73bbbefb7dddf739fdd776fbb8bbbbfb5ddb01bcccf6aef73be577077beeefbeef5f7df7f6aee6dbeeefbbbdceedf5deeeee1f7b5cfabbb9ef5ddd71dd6df77777f6b83bdabbaeee7df60c1bd5dcdf5dded70f5ddddeefb6efef5ddd73bfb5772b9df3ffed777dddeeff5dd77ddf7ff6aeef7dc77b5773dd71eeefbf776cfb6fb9eeef997ce5b7dfaeeebefbffffb5dd777bbf777b5ddbee7dabbbe317ddffdaeefbbbd77eeef995cfbdd771bebb86fbb8f75dcccfdddddcef5f3bd77777dbdae7bbb836deb9eb9cebbbbb9ddefbeee777ccdeb9f6bbbd7cedeaef99eebbe657777bae7f6b8ebbbbbdddddb5f3eee3fdddd777daeeff77705f3efbfeebbdf7defff
    (by decide +kernel)

theorem exR25_2 : Ok 2 5 2 1 := ok_intro
    0x3c6fbb8fdaeeebbf9971df7d772eeeef8bedbbfb5dcdf777dddfee7d7dfdaff
    (by decide +kernel)

/-- The stream of `exR25_2` with its bit `100` flipped fails. -/
theorem exR25_2_flip : chunkR 2 5 2 1
    0x3c6fbb8fdaeeebbf9971df7d772eeeef8bedbafb5dcdf777dddfee7d7dfdaff = false := by
  decide +kernel
/-- The stream of `exR25_1` does not check the class `2 mod 3`. -/
theorem exR25_1_wrong : chunkR 2 5 2 1
    0x631bee3fb577df772bbbf777dbd5cfeeee57cee7b5cfb5dce3dabbb7abbffef5dd7775dddcaeee1c7dfbd775c00efed5dcdeaee37aeefaeef8c5dc3bd73bb9ddd7df73bbbefb7dddf739fdd776fbb8bbbbfb5ddb01bcccf6aef73be577077beeefbeef5f7df7f6aee6dbeeefbbbdceedf5deeeee1f7b5cfabbb9ef5ddd71dd6df77777f6b83bdabbaeee7df60c1bd5dcdf5dded70f5ddddeefb6efef5ddd73bfb5772b9df3ffed777dddeeff5dd77ddf7ff6aeef7dc77b5773dd71eeefbf776cfb6fb9eeef997ce5b7dfaeeebefbffffb5dd777bbf777b5ddbee7dabbbe317ddffdaeefbbbd77eeef995cfbdd771bebb86fbb8f75dcccfdddddcef5f3bd77777dbdae7bbb836deb9eb9cebbbbb9ddefbeee777ccdeb9f6bbbd7cedeaef99eebbe657777bae7f6b8ebbbbbdddddb5f3eee3fdddd777daeeff77705f3efbfeebbdf7defff = false := by
  decide +kernel
/-- The class `0 mod 3` (not a unit) is rejected. -/
theorem exR25_0 : chunkR 2 5 0 1 0x631bee3fb577df772bbbf777dbd5cfeeee57cee7b5cfb5dce3dabbb7abbffef5dd7775dddcaeee1c7dfbd775c00efed5dcdeaee37aeefaeef8c5dc3bd73bb9ddd7df73bbbefb7dddf739fdd776fbb8bbbbfb5ddb01bcccf6aef73be577077beeefbeef5f7df7f6aee6dbeeefbbbdceedf5deeeee1f7b5cfabbb9ef5ddd71dd6df77777f6b83bdabbaeee7df60c1bd5dcdf5dded70f5ddddeefb6efef5ddd73bfb5772b9df3ffed777dddeeff5dd77ddf7ff6aeef7dc77b5773dd71eeefbf776cfb6fb9eeef997ce5b7dfaeeebefbffffb5dd777bbf777b5ddbee7dabbbe317ddffdaeefbbbd77eeef995cfbdd771bebb86fbb8f75dcccfdddddcef5f3bd77777dbdae7bbb836deb9eb9cebbbbb9ddefbeee777ccdeb9f6bbbd7cedeaef99eebbe657777bae7f6b8ebbbbbdddddb5f3eee3fdddd777daeeff77705f3efbfeebbdf7defff = false := by
  decide +kernel
/-- `r < 3^m` is required: `4 mod 3` is rejected although `4 % 3 = 1`. -/
theorem exR25_4 : chunkR 2 5 4 1
    0x631bee3fb577df772bbbf777dbd5cfeeee57cee7b5cfb5dce3dabbb7abbffef5dd7775dddcaeee1c7dfbd775c00efed5dcdeaee37aeefaeef8c5dc3bd73bb9ddd7df73bbbefb7dddf739fdd776fbb8bbbbfb5ddb01bcccf6aef73be577077beeefbeef5f7df7f6aee6dbeeefbbbdceedf5deeeee1f7b5cfabbb9ef5ddd71dd6df77777f6b83bdabbaeee7df60c1bd5dcdf5dded70f5ddddeefb6efef5ddd73bfb5772b9df3ffed777dddeeff5dd77ddf7ff6aeef7dc77b5773dd71eeefbf776cfb6fb9eeef997ce5b7dfaeeebefbffffb5dd777bbf777b5ddbee7dabbbe317ddffdaeefbbbd77eeef995cfbdd771bebb86fbb8f75dcccfdddddcef5f3bd77777dbdae7bbb836deb9eb9cebbbbb9ddefbeee777ccdeb9f6bbbd7cedeaef99eebbe657777bae7f6b8ebbbbbdddddb5f3eee3fdddd777daeeff77705f3efbfeebbdf7defff = false := by
  decide +kernel

theorem long_stopping_AL5_25 (N : ℕ) : ∃ n L, N ≤ L ∧ 1 ≤ n ∧ kstepT^[L + 2] n = 1 ∧
    (∀ i < L + 2, kstepT^[i] n ≠ 1) ∧
    (5 : ℕ) * Real.log n - 2 * (2 : ℕ) * Real.log 3 ≤
      ((5 : ℕ) * Real.log 2 - (2 : ℕ) * Real.log 3) * (L + 2 : ℕ) :=
  long_stopping_AL (units_of_covered (ok_sound exR25_1) (ok_sound exR25_2)) N

end Collatz.LSA.V5

/--
info: 'Collatz.LSA.V5.ok_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Collatz.LSA.V5.ok_sound

/--
info: 'Collatz.LSA.V5.long_stopping_AL5_25' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Collatz.LSA.V5.long_stopping_AL5_25

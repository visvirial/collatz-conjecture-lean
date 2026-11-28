import Collatz.LongStopAL2
import Collatz.LSA.V3

/-!
# Soundness of the version 3 kernel check (`Collatz/LSA/V3.lean`)

`Collatz.LSA.V3.chunk P Q F r0 js Ts ms c = true` gives `Covered P Q r M` for the class
`(r, M) = cls r0 3 js`, as `Collatz.LSA.chunk_sound` (version 1) and
`Collatz.LSA.V2.chunk_sound` (version 2) do, so the assembly (`covered_split`, `units_of_covered`,
`long_stopping_AL`) is shared. The certificate (masks `ms`, tree `c`), like the hints (bands
`Ts`, fuel `F`), only steers the search: any values give a sound check. The one new fact is that
a selection `sel f m` of a valid frontier is valid (`sel_ok`).
-/

namespace Collatz.LSA.V3

open Collatz.LSA.V2 (EL ELOK)

lemma sel_ok {P Q r M : ℕ} : ∀ (f : EL) (m : ℕ), ELOK P Q r M f → ELOK P Q r M (sel f m)
  | .nil, _, _ => trivial
  | .cons x p d t, m, h => by
    have ht := sel_ok t (m >>> 1) h.2
    show ELOK P Q r M (Bool.rec (motive := fun _ => EL)
      (Bool.rec (motive := fun _ => EL) (sel t (m >>> 1))
        (EL.cons x p d (sel t (m >>> 1))) (Nat.beq (m &&& 1) 1))
      EL.nil (Nat.beq m 0))
    cases Nat.beq m 0
    · cases Nat.beq (m &&& 1) 1
      · exact ht
      · exact ⟨h.1, ht⟩
    · trivial

lemma cover_sound (P Q F : ℕ) : ∀ (Ts : List ℕ) (c : CT) (r M : ℕ) (f : EL), ELOK P Q r M f →
    cover P Q F Ts c f = true → Covered P Q r M := by
  intro Ts
  induction Ts with
  | nil => intro c r M f _ h; exact absurd h (by simp [cover])
  | cons T Ts ih =>
    intro c r M f hf h
    cases c with
    | leaf => exact absurd h (by simp [cover])
    | node m0 m1 m2 c0 c1 c2 =>
      have e : cover P Q F (T :: Ts) (CT.node m0 m1 m2 c0 c1 c2) f =
          Bool.rec (motive := fun _ => Bool) false
            (Bool.rec (motive := fun _ => Bool) false
              (V2.child P Q T F 2 (sel f m2) (cover P Q F Ts c2))
              (V2.child P Q T F 1 (sel f m1) (cover P Q F Ts c1)))
            (V2.child P Q T F 0 (sel f m0) (cover P Q F Ts c0)) := rfl
      rw [e] at h
      revert h
      cases h0 : V2.child P Q T F 0 (sel f m0) (cover P Q F Ts c0)
      · intro h; exact absurd h (by simp)
      cases h1 : V2.child P Q T F 1 (sel f m1) (cover P Q F Ts c1)
      · intro h; exact absurd h (by simp)
      intro h2
      have c0' := V2.covered_of_res (j := 0) (sel_ok f m0 hf) (fun g hg hc => ih c0 _ _ g hg hc) h0
      have c1' := V2.covered_of_res (j := 1) (sel_ok f m1 hf) (fun g hg hc => ih c1 _ _ g hg hc) h1
      have c2' := V2.covered_of_res (j := 2) (sel_ok f m2 hf) (fun g hg hc => ih c2 _ _ g hg hc) h2
      simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at c0' c1'
      exact covered_split c0' c1' c2'

lemma desc_sound (P Q F : ℕ) (c : CT) : ∀ (js Ts ms : List ℕ) (r M : ℕ) (f : EL), r < M →
    (∀ j ∈ js, j < 3) → ELOK P Q r M f → desc P Q F js Ts ms c f = true →
    Covered P Q (cls r M js).1 (cls r M js).2 := by
  intro js
  induction js with
  | nil => intro Ts ms r M f _ _ hf h; exact cover_sound P Q F Ts c r M f hf h
  | cons j js ih =>
    intro Ts ms r M f hr hj hf h
    have hj3 := hj j (List.mem_cons_self ..)
    have hr' : r + j * M < 3 * M := by nlinarith
    have hjs : ∀ i ∈ js, i < 3 := fun i hi => hj i (List.mem_cons_of_mem _ hi)
    cases Ts with
    | nil => exact absurd h (by simp [desc])
    | cons T Ts =>
      cases ms with
      | nil => exact absurd h (by simp [desc])
      | cons m ms =>
        have e : desc P Q F (j :: js) (T :: Ts) (m :: ms) c f =
            V2.child P Q T F j (sel f m) (desc P Q F js Ts ms c) := rfl
        rw [e] at h
        have hres := V2.ext_sound P Q T F j r M (sel f m) (sel_ok f m hf)
        show Covered P Q (cls (r + j * M) (3 * M) js).1 (cls (r + j * M) (3 * M) js).2
        unfold V2.child at h
        revert h hres
        cases V2.ext P Q T F j (sel f m) with
        | none => intro _ hres; exact covered_sub js _ _ hr' hjs hres
        | some g => intro h hres; exact ih Ts ms _ _ g hr' hjs hres h

/-- **Soundness of a version 3 chunk**, for every certificate. -/
theorem chunk_sound {P Q F r0 : ℕ} {js Ts ms : List ℕ} {c : CT} (hr0 : r0 = 1 ∨ r0 = 2)
    (hjs : ∀ j ∈ js, j < 3) (h : chunk P Q F r0 js Ts ms c = true) :
    Covered P Q (cls r0 3 js).1 (cls r0 3 js).2 := by
  apply desc_sound P Q F c js Ts ms r0 3 _ (by omega) hjs _ h
  refine ⟨⟨0, 0, by simp, fun t => ?_⟩, trivial⟩
  simp [oddCount]

/-- `chunk_sound` with the digit condition as a `Bool` (provable by `rfl`), for generated files. -/
theorem chunk_sound' {P Q F r0 : ℕ} {js Ts ms : List ℕ} {c : CT} (hr0 : r0 = 1 ∨ r0 = 2)
    (hjs : js.all (fun j => Nat.blt j 3) = true) (h : chunk P Q F r0 js Ts ms c = true) :
    Covered P Q (cls r0 3 js).1 (cls r0 3 js).2 :=
  chunk_sound hr0 (fun j hj => by simpa [Nat.blt_eq] using List.all_eq_true.mp hjs j hj) h

/-! A small check (ratio `2/5`, as `Collatz.LSA.long_stopping_AL_25`) through version 3, with
the certificates printed by `scripts/al_cert.c`. -/

theorem ex25_1 : chunk 2 5 64 1 [] [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,
    15,15,15,15,15,15,15,15,15,15] []
    (.node 0x1 0x1 0x1 .leaf .leaf (.node 0x7 0x6 0x7 (.node 0x6 0x2e 0x14 (.node 0x4 0x20 0x4
    .leaf .leaf .leaf) (.node 0x1a0 0x138 0x1b7 (.node 0x4 0x4 0x54 .leaf .leaf (.node 0x10 0x10
    0x92 .leaf .leaf (.node 0x50 0x4 0x4 (.node 0x4 0x20 0x4 .leaf .leaf .leaf) .leaf .leaf)))
    (.node 0x15c 0x6 0x14 (.node 0x34a 0x40 0x40 (.node 0x210 0x42 0xd0 (.node 0x20 0x4 0x4
    .leaf .leaf .leaf) (.node 0x4 0x20 0x4 .leaf .leaf .leaf) (.node 0x80 0x80 0x12 .leaf .leaf
    (.node 0x4 0x20 0x4 .leaf .leaf .leaf))) .leaf .leaf) (.node 0x20 0x4 0x4 .leaf .leaf .leaf)
    (.node 0x26 0x20 0x20 (.node 0x10 0x10 0x42 .leaf .leaf (.node 0x20 0x4 0x4 .leaf .leaf
    .leaf)) .leaf .leaf)) (.node 0x7a7 0xa0 0x28 (.node 0x884 0xa800 0x295 (.node 0x42 0x10 0x10
    (.node 0x20 0x4 0x4 .leaf .leaf .leaf) .leaf .leaf) (.node 0x42 0x10 0x10 (.node 0x20 0x4
    0x4 .leaf .leaf .leaf) .leaf .leaf) (.node 0x112 0x140 0x500 (.node 0x83 0x10 0x10 (.node
    0x4 0x50 0x4 .leaf (.node 0x4 0x20 0x4 .leaf .leaf .leaf) .leaf) .leaf .leaf) (.node 0x4
    0x20 0x4 .leaf .leaf .leaf) (.node 0x4 0x4 0x20 .leaf .leaf .leaf))) (.node 0x4 0x4 0x20
    .leaf .leaf .leaf) (.node 0x4 0x20 0x4 .leaf .leaf .leaf))) (.node 0x10 0x10 0x1a .leaf
    .leaf (.node 0x12 0x52 0x50 (.node 0x34 0x4 0x4 (.node 0x4 0x4 0x50 .leaf .leaf (.node 0x20
    0x4 0x4 .leaf .leaf .leaf)) .leaf .leaf) (.node 0x80 0x80 0x16 .leaf .leaf (.node 0x10 0x10
    0x42 .leaf .leaf (.node 0x4 0x4 0x20 .leaf .leaf .leaf))) (.node 0x4 0x20 0x4 .leaf .leaf
    .leaf)))) (.node 0x14 0x4 0x4 (.node 0x34 0x4 0x4 (.node 0x50 0x4 0x4 (.node 0x4 0x20 0x4
    .leaf .leaf .leaf) .leaf .leaf) .leaf .leaf) .leaf .leaf) (.node 0xe 0x1f 0xf (.node 0x54
    0x4 0x4 (.node 0x50 0x71 0x18 (.node 0x20 0x20 0x26 .leaf .leaf (.node 0x42 0x10 0x10 (.node
    0x4 0x4 0x20 .leaf .leaf .leaf) .leaf .leaf)) (.node 0x4 0xb4 0x4 .leaf (.node 0x42 0x60
    0x108 (.node 0x4 0x20 0x4 .leaf .leaf .leaf) (.node 0x20 0x4 0x4 .leaf .leaf .leaf) (.node
    0x4 0x4 0x20 .leaf .leaf .leaf)) .leaf) (.node 0x4 0x20 0x4 .leaf .leaf .leaf)) .leaf .leaf)
    (.node 0xc 0xa9 0x2cc (.node 0x4 0x14 0x4 .leaf (.node 0x34 0x4 0x4 (.node 0x4 0x4 0x50
    .leaf .leaf (.node 0x20 0x4 0x4 .leaf .leaf .leaf)) .leaf .leaf) .leaf) (.node 0x30 0x26
    0xb6 (.node 0x4 0x20 0x4 .leaf .leaf .leaf) (.node 0x4 0x90 0x4 .leaf (.node 0x20 0x4 0x4
    .leaf .leaf .leaf) .leaf) (.node 0x97 0x400 0x400 (.node 0x202 0x28 0xa0 (.node 0x4 0x20 0x4
    .leaf .leaf .leaf) (.node 0x4 0x4 0x20 .leaf .leaf .leaf) (.node 0x20 0x4 0x4 .leaf .leaf
    .leaf)) .leaf .leaf)) (.node 0x28 0x208 0x3ea (.node 0x20 0x4 0x4 .leaf .leaf .leaf) (.node
    0x4 0x20 0x4 .leaf .leaf .leaf) (.node 0x40c 0xa8 0x3483 (.node 0x4 0x50 0x4 .leaf (.node
    0x20 0x4 0x4 .leaf .leaf .leaf) .leaf) (.node 0x10 0x42 0x10 .leaf (.node 0x20 0x4 0x4 .leaf
    .leaf .leaf) .leaf) (.node 0xa 0xc48 0x140 (.node 0x4 0x4 0x20 .leaf .leaf .leaf) (.node
    0x482 0x10 0x10 (.node 0x4 0x4 0x90 .leaf .leaf (.node 0x4 0x4 0x20 .leaf .leaf .leaf))
    .leaf .leaf) (.node 0x20 0x4 0x4 .leaf .leaf .leaf))))) (.node 0xbf 0xa8 0x2c (.node 0x183
    0xd01 0xd7a (.node 0x40 0x10a 0x40 .leaf (.node 0x14 0x80 0x80 (.node 0x20 0x4 0x4 .leaf
    .leaf .leaf) .leaf .leaf) .leaf) (.node 0x10 0x10 0xb2 .leaf .leaf (.node 0x180 0x28 0x122
    (.node 0x4 0x4 0x20 .leaf .leaf .leaf) (.node 0x4 0x20 0x4 .leaf .leaf .leaf) (.node 0x4 0x4
    0xa0 .leaf .leaf (.node 0x4 0x4 0x20 .leaf .leaf .leaf)))) (.node 0xb8e 0x4003 0x2c22 (.node
    0x140a 0x280 0xa0 (.node 0x100 0x100 0x2a .leaf .leaf (.node 0x4 0x4 0x50 .leaf .leaf (.node
    0x20 0x4 0x4 .leaf .leaf .leaf))) (.node 0x20 0x4 0x4 .leaf .leaf .leaf) (.node 0x20 0x4 0x4
    .leaf .leaf .leaf)) (.node 0x50 0x4 0x4 (.node 0x20 0x4 0x4 .leaf .leaf .leaf) .leaf .leaf)
    (.node 0x1e0 0xa 0x28 (.node 0x250 0x4 0x4 (.node 0x90 0x4 0x4 (.node 0x20 0x4 0x4 .leaf
    .leaf .leaf) .leaf .leaf) .leaf .leaf) (.node 0x20 0x4 0x4 .leaf .leaf .leaf) (.node 0x4
    0x20 0x4 .leaf .leaf .leaf)))) (.node 0x10 0x10 0x42 .leaf .leaf (.node 0x4 0x20 0x4 .leaf
    .leaf .leaf)) (.node 0x50 0x12 0x54 (.node 0x4 0x20 0x4 .leaf .leaf .leaf) (.node 0x20 0x4
    0x4 .leaf .leaf .leaf) (.node 0x54 0x80 0x80 (.node 0xc0 0x14 0x84 (.node 0x4 0x4 0x20 .leaf
    .leaf .leaf) (.node 0x4 0x20 0x4 .leaf .leaf .leaf) (.node 0x4 0x4 0x20 .leaf .leaf .leaf))
    .leaf .leaf)))))) = true := by
  decide +kernel
theorem ex25_2 : chunk 2 5 64 2 [] [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,
    15,15,15,15,15,15,15,15,15,15] []
    (.node 0x1 0x1 0x1 .leaf (.node 0x4 0x4 0x6 .leaf .leaf (.node 0x12 0x18 0x1b (.node 0x4 0x4
    0x34 .leaf .leaf (.node 0x4 0x4 0x50 .leaf .leaf (.node 0x4 0x4 0x20 .leaf .leaf .leaf)))
    (.node 0x20 0x4 0x4 .leaf .leaf .leaf) (.node 0x80 0x28b 0x80 .leaf (.node 0x140 0x414 0x500
    (.node 0x4 0x4 0x20 .leaf .leaf .leaf) (.node 0x100 0x100 0x24 .leaf .leaf (.node 0x4 0x30
    0x4 .leaf (.node 0x20 0x4 0x4 .leaf .leaf .leaf) .leaf)) (.node 0x4 0x4 0x20 .leaf .leaf
    .leaf)) .leaf))) .leaf) = true := by
  decide +kernel

theorem long_stopping_AL3_25 (N : ℕ) : ∃ n L, N ≤ L ∧ 1 ≤ n ∧ kstepT^[L + 2] n = 1 ∧
    (∀ i < L + 2, kstepT^[i] n ≠ 1) ∧
    (5 : ℕ) * Real.log n - 2 * (2 : ℕ) * Real.log 3 ≤
      ((5 : ℕ) * Real.log 2 - (2 : ℕ) * Real.log 3) * (L + 2 : ℕ) :=
  long_stopping_AL (units_of_covered (chunk_sound' (Or.inl rfl) rfl ex25_1)
    (chunk_sound' (Or.inr rfl) rfl ex25_2)) N

/-! Negative tests: a wrong certificate makes the check fail. `ex25_2_bad` is the certificate of
`ex25_2` with the mask of the closed child `0` of the root changed from `0x1` (its only entry,
which closes it) to `0` (nothing selected: the child stays open, and its certificate `leaf` cannot
cover it); `ex25_2_bad'` has all masks `0`. -/

theorem ex25_2_bad : chunk 2 5 64 2 [] [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,
    15,15,15,15,15,15,15,15,15,15] []
    (.node 0 0x1 0x1 .leaf (.node 0x4 0x4 0x6 .leaf .leaf (.node 0x12 0x18 0x1b (.node 0x4 0x4
    0x34 .leaf .leaf (.node 0x4 0x4 0x50 .leaf .leaf (.node 0x4 0x4 0x20 .leaf .leaf .leaf)))
    (.node 0x20 0x4 0x4 .leaf .leaf .leaf) (.node 0x80 0x28b 0x80 .leaf (.node 0x140 0x414 0x500
    (.node 0x4 0x4 0x20 .leaf .leaf .leaf) (.node 0x100 0x100 0x24 .leaf .leaf (.node 0x4 0x30
    0x4 .leaf (.node 0x20 0x4 0x4 .leaf .leaf .leaf) .leaf)) (.node 0x4 0x4 0x20 .leaf .leaf
    .leaf)) .leaf))) .leaf) = false := by
  decide +kernel
theorem ex25_2_bad' : chunk 2 5 64 2 [] [15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,
    15,15,15,15,15,15,15,15,15,15] []
    (.node 0 0 0 .leaf (.node 0 0 0 .leaf .leaf (.node 0 0 0 (.node 0 0 0 .leaf .leaf (.node 0 0
    0 .leaf .leaf (.node 0 0 0 .leaf .leaf .leaf))) (.node 0 0 0 .leaf .leaf .leaf) (.node 0 0 0
    .leaf (.node 0 0 0 (.node 0 0 0 .leaf .leaf .leaf) (.node 0 0 0 .leaf .leaf (.node 0 0 0
    .leaf (.node 0 0 0 .leaf .leaf .leaf) .leaf)) (.node 0 0 0 .leaf .leaf .leaf)) .leaf)))
    .leaf) = false := by
  decide +kernel

end Collatz.LSA.V3

/--
info: 'Collatz.LSA.V3.long_stopping_AL3_25' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Collatz.LSA.V3.long_stopping_AL3_25

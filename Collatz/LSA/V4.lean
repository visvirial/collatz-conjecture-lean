module

public import Collatz.LSA.V3

@[expose] public section


/-!
# Applegate–Lagarias tree search in the kernel, version 4: compact statements (no Mathlib)

The same check as version 3 (`Collatz/LSA/V3.lean`, unchanged: every leaf is checked by
`V3.chunkN` with the arguments of version 3), with statements that are cheap to store and to
import. A version 3 chunk theorem `V3.chunkN P Q F r0 js Ts n = true` holds its digit list `js`
and band list `Ts` as `List ℕ` terms (a few expression nodes per entry), the assembly theorem
using it repeats both lists and the certificate `n` as implicit arguments of `chunkN_sound'`, and
every leaf costs three declarations (chunk theorem, its auxiliary `decide` lemma, leaf conversion;
about 470 bytes of `.olean` each, more than its certificate). Version 4:

* `chunkR P Q F r m T n` checks the leaf class `r mod 3^m` given by `r` and `m`: the digits
  `r0 = r % 3` and `js` (the next `m - 1` base `3` digits of `r`, least significant first, as
  `digits(r, m)` in `scripts/gen_al.py`) are computed by the kernel, and `chunkR` itself checks
  `r < 3^m` and `r % 3 ≠ 0`; the bands are packed into one number `T` (`tl`: `12`-bit digits,
  least significant first, the digit `T_i + 1` for the `i`-th band, ending at the first digit `0`);
* `blk` checks a whole subtree (a "unit" of a few leaves) described by one number `x`: its
  shape and, for every leaf, its `T` and `n`;
* the generated chunk theorem is `Ok P Q r m := ∃ x, blk P Q 64 64 r m x = true` for the root
  `r mod 3^m` of the unit: the description `x` only steers the check (every `x` gives a sound
  check), so the statement, and the assembly using it, holds no list and no certificate.

Soundness: `Collatz.LSA.V4.chunkR_sound`, `blk_sound` and `ok_sound` in
`Collatz/LongStopAL4.lean`.
-/

namespace Collatz.LSA.V4

-- Recursors have no compiled code; these definitions are only evaluated by the kernel.
noncomputable section

/-- The lowest `k` base `3` digits of `x`, least significant first. -/
def dg : Nat → Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => List.nil)
    (fun _ ih x => List.cons (Nat.mod x 3) (ih (Nat.div x 3)))

/-- The bands packed in `x`: the `12`-bit digits of `x` (least significant first) minus one, up to
the first digit `0`, at most `fuel` of them. -/
def tl : Nat → Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => List.nil)
    (fun _ ih x =>
      Bool.rec (motive := fun _ => List Nat)
        (List.cons (Nat.sub (Nat.land x 4095) 1) (ih (Nat.shiftRight x 12)))
        List.nil (Nat.beq (Nat.land x 4095) 0))

/-- The version 3 check of the class `r mod 3^m` (`r < 3^m`, `r % 3 ≠ 0`; else `false`) with the
bands packed in `T` and the certificate `n`. -/
def chunkR (P Q F r m T n : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool)
      (V3.chunkN P Q F (Nat.mod r 3) (dg (Nat.sub m 1) (Nat.div r 3)) (tl 1024 T) n)
      false (Nat.beq (Nat.mod r 3) 0))
    (Nat.blt r (Nat.pow 3 m))

/-- The subtree of the prefix tree below the class `r mod 3^m`, checked leaf by leaf with
`chunkR`, as described by `x` (depth at most the fuel). `x` is a bit string of `V3` fields
(least significant bit first): a leaf is the bit `0` followed by the fields `T` and `n` of its
`chunkR`; a split class is the bit `1` followed by the fields `⟦c0⟧, ⟦c1⟧, ⟦c2⟧` of its children
`r + j·3^m mod 3^(m+1)`. Any `x` gives some tree, so only the shape of the statement matters. -/
def blk (P Q F : Nat) : Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Bool) (fun _ _ _ => false)
    (fun _ ih r m x =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (ih (Nat.add r (Nat.mul 2 (Nat.pow 3 m))) (Nat.add m 1)
              (V3.fv (V3.fr (V3.fr (Nat.shiftRight x 1)))))
            (ih (Nat.add r (Nat.pow 3 m)) (Nat.add m 1) (V3.fv (V3.fr (Nat.shiftRight x 1)))))
          (ih r (Nat.add m 1) (V3.fv (Nat.shiftRight x 1))))
        (chunkR P Q F r m (V3.fv (Nat.shiftRight x 1)) (V3.fv (V3.fr (Nat.shiftRight x 1))))
        (Nat.beq (V3.lo x 1) 0))

/-- The statement of a generated chunk theorem: the subtree below the class `r mod 3^m` passes
`blk` (fuel `64`, chain fuel `F = 64`) for some description `x`. -/
@[reducible] def Ok (P Q r m : Nat) : Prop := ∃ x, blk P Q 64 64 r m x = true

/-- `Ok` from a description that passes `blk`. -/
theorem ok_intro {P Q r m : Nat} (x : Nat) (h : blk P Q 64 64 r m x = true) : Ok P Q r m :=
  ⟨x, h⟩

/-- The number with the `32768`-bit digits `cs` (least significant first). The generated modules
write a long witness of `blk` as `join [c0, c1, ...]`: Lean parses a numeral in time quadratic in
its length (about 20 s for 300000 hexadecimal digits), a list of short ones in linear time. -/
def join : List Nat → Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun c _ ih => Nat.lor c (Nat.shiftLeft ih 32768))

end

end Collatz.LSA.V4

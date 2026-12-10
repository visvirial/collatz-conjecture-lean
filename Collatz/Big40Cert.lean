/-!
# Kernel certificates for the convergents used up to `2^40`

* `upper`: `3^10781274 < 2^17087915` (so `log₂ 3 < 17087915 / 10781274`);
* `lower`: `2^16785921 < 3^10590737` (so `16785921 / 10590737 < log₂ 3`);
* `powBound`: `2^17087914 < 3^10781274` (the coefficient stopping time level).

The kernel refuses `Nat.pow` with an exponent above `2^24`, so the exponents are written as
`1048576 * q + r` and split with `Nat.pow_add` and `Nat.pow_mul` (numerals of about `1.7 · 10^7`
bits). As in `CollatzBig.CircuitCert`, each statement is quantified over a function `p` equal to
`^`, so that it can be transported to Mathlib's `Monoid.npow` by a defeq check under the binder
(`Collatz.Big40Kernel`). This module imports nothing.
-/

namespace Collatz.Big40Cert

theorem upper (p : Nat → Nat → Nat) (hp : ∀ a b, p a b = a ^ b) :
    p 3 (1048576 * 10 + 295514) < p 2 (1048576 * 16 + 310699) := by
  rw [hp, hp, Nat.pow_add 3 (1048576 * 10) 295514, Nat.pow_mul 3 1048576 10,
    Nat.pow_add 2 (1048576 * 16) 310699, Nat.pow_mul 2 1048576 16]
  decide +kernel

theorem lower (p : Nat → Nat → Nat) (hp : ∀ a b, p a b = a ^ b) :
    p 2 (1048576 * 16 + 8705) < p 3 (1048576 * 10 + 104977) := by
  rw [hp, hp, Nat.pow_add 2 (1048576 * 16) 8705, Nat.pow_mul 2 1048576 16,
    Nat.pow_add 3 (1048576 * 10) 104977, Nat.pow_mul 3 1048576 10]
  decide +kernel

theorem powBound (p : Nat → Nat → Nat) (hp : ∀ a b, p a b = a ^ b) :
    p 2 (1048576 * 16 + 310698) < p 3 (1048576 * 10 + 295514) := by
  rw [hp, hp, Nat.pow_add 2 (1048576 * 16) 310698, Nat.pow_mul 2 1048576 16,
    Nat.pow_add 3 (1048576 * 10) 295514, Nat.pow_mul 3 1048576 10]
  decide +kernel

end Collatz.Big40Cert

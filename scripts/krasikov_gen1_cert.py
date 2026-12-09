#!/usr/bin/env python3
"""Find the certificate used in Collatz/KrasikovGen1.lean (Krasikov's method with the child
(2m - 1)/3, i.e. exponents 1 <= a <= A).

Usage: krasikov_gen1_cert.py H A K U V [ITERS [CHUNK [CB]]]

Hypothesis classes are residues mod M = 3^H; a node is known mod 3M, which determines the
residues mod M of its children (2^a m - 1)/3 for 1 <= a <= A.  With c = U/V we look for
C_r >= 0 with

  sum_a C_{child} W_a >= C_{s mod M} 2^K     for every s mod 3M prime to 3,

where W_a are integers with W_a^V 2^(aU) <= 3^U 2^(KV), i.e. W_a / 2^K <= (3/2^a)^c (W_0 = 0 is
unused).  The C_r come from the damped power iteration C <- (C + min_s sum_a C_child W_a/2^K)/2
(normalized), are rounded down to (CB-1)-bit integers, and the integer inequalities are checked
exactly.

Output (stdout): the instance section of the Lean file -- the constants packed into one natural
number `KG1C` (CB bits per residue), the weights `KG1W`, and the kernel checks in pieces of CHUNK
residues.  Needs numpy.  The file uses
`krasikov_gen1_cert.py 10 30 40 8417 10000 2000 2187` (about a minute).
"""
import sys
import numpy as np
sys.set_int_max_str_digits(0)


def certificate(H, A, K, U, V, ITERS, CB):
    """The constants Ci (residues mod 3^H, CB-bit integers) and the weights W, checked exactly."""
    M = 3 ** H
    T = 3 * M
    c = U / V
    SCALE = 2 ** (CB - 1)

    # the nodes s mod 3M prime to 3 and their children (exponent a, child mod M); a = 0: no child
    S = np.array([s for s in range(T) if s % 3], dtype=np.int64)
    KA, KC = [], []
    for a in range(1, A + 1):
        n = (pow(2, a, T) * S) % T
        ok = (n % 9 == 4) | (n % 9 == 7)
        KA.append(np.where(ok, a, 0))
        KC.append(np.where(ok, (n - 1) // 3 % M, 0))
    KA = np.stack(KA, 1)
    KC = np.stack(KC, 1)
    R = S % M

    # integer weights W_a <= 2^K (3/2^a)^c, checked exactly through V-th powers
    W = [0] * (A + 1)
    for a in range(1, A + 1):
        w = int(2 ** K * (3 / 2 ** a) ** c) + 1
        while w ** V * 2 ** (a * U) > 3 ** U * 2 ** (K * V):
            w -= 1
        W[a] = w

    # damped power iteration
    WM = np.array([w / 2 ** K for w in W])[KA]
    mask = np.arange(M) % 3 != 0
    C = np.where(mask, 1.0, 0.0)
    for it in range(ITERS):
        new = np.full(M, np.inf)
        np.minimum.at(new, R, (WM * C[KC]).sum(1))
        new[~mask] = 0.0
        lmin = (new[mask] / C[mask]).min()
        new = (new + C) / 2
        C = new / new.max()
    print("lambda_min (float) =", lmin, file=sys.stderr)

    Ci = [int(x * (SCALE - 1)) for x in C]
    KAl, KCl, Rl = KA.tolist(), KC.tolist(), R.tolist()
    LHS = [sum(Ci[ch] * W[a] for a, ch in zip(ka, kc) if a) for ka, kc in zip(KAl, KCl)]
    ok = all(lhs >= Ci[r] * 2 ** K for lhs, r in zip(LHS, Rl))
    slack = min(lhs / (Ci[r] * 2 ** K) for lhs, r in zip(LHS, Rl) if Ci[r] > 0)
    print("exact check:", ok, " min ratio =", slack, " C(5) =", Ci[5 % M], " min C =",
          min(Ci[r] for r in range(M) if r % 3), file=sys.stderr)
    assert ok and Ci[5 % M] > 0 and max(Ci) < 2 ** CB
    return Ci, W


def main():
    H, A, K, U, V = map(int, sys.argv[1:6])
    ITERS = int(sys.argv[6]) if len(sys.argv) > 6 else 1000
    CHUNK = int(sys.argv[7]) if len(sys.argv) > 7 else 3 ** (H + 1) // 27
    CB = int(sys.argv[8]) if len(sys.argv) > 8 else 21  # bits per constant
    M = 3 ** H
    T = 3 * M
    Ci, W = certificate(H, A, K, U, V, ITERS, CB)
    WB = max(W).bit_length()

    # the constants packed into one number (CB bits per residue), likewise the weights
    BC = sum(x << (CB * r) for r, x in enumerate(Ci))
    BW = sum(x << (WB * a) for a, x in enumerate(W))
    assert T % CHUNK == 0
    NP = T // CHUNK
    nm = f"kg1c{H}"
    Cf = f"(kgTab KG1C {CB})"
    Wf = f"(kgTab KG1W {WB})"
    out = []
    out.append(f"/-! ## The instance mod `3^{H}` -/\n")
    out.append(f"/-- The constants on the residues mod `3^{H}` ({CB} bits each). -/")
    out.append(f"def KG1C : ℕ := {BC}\n")
    out.append(f"/-- The weights `W a ≤ 2^{K} (3/2^a)^({U}/{V})` for `1 ≤ a ≤ {A}` ({WB} bits each). -/")
    out.append(f"def KG1W : ℕ := {BW}\n")
    out.append(f"theorem kg1w{H} : KGWeights {Wf} {A} {K} {U} {V} := by")
    out.append(f"  apply kgWeights_of_kall")
    out.append(f"  decide +kernel\n")
    out.append("section Pieces")
    out.append("")
    out.append("/- Checked one after the other, so that the kernel's intermediate numbers of the pieces do")
    out.append("not stay alive together. -/")
    out.append("set_option Elab.async false")
    out.append("")
    for j in range(NP):
        out.append(f"theorem {nm}_{j} : kallFrom (kg1Ok {Cf} {Wf} {M} {A} {K}) {j * CHUNK} {CHUNK} = true := by\n  decide +kernel")
    out.append("")
    out.append("end Pieces")
    expr = f"{nm}_0"
    for j in range(1, NP):
        expr = f"(kallFrom_append {expr} {nm}_{j})"
    out.append("")
    out.append(f"theorem {nm} : KG1Cert {Cf} {Wf} {M} {A} {K} := by")
    out.append(f"  apply kg1Cert_of_kall")
    out.append(f"  have h := {expr}")
    out.append(f"  simpa [kallFrom] using h\n")
    out.append(f"theorem {nm}_five : 0 < {Cf[1:-1]} (5 % {M}) := by decide +kernel\n")
    out.append(f"""open Classical in
/-- **At least `κ N^({U}/{V})` integers `n ≤ N` reach `1`** (`{U}/{V} = {U/V}`), by Krasikov's
method with the child `(2m - 1)/3` and constants mod `3^{H}`. -/
theorem card_reachesOne_ge_rpow_krasikov1 :
    ∃ κ : ℝ, 0 < κ ∧ ∀ N : ℕ, 5 ≤ N →
      κ * (N : ℝ) ^ (({U} : ℝ) / {V}) ≤ (((range (N + 1)).filter ReachesOne).card : ℝ) := by
  obtain ⟨κ, hκ, h⟩ := card_reachesOne_ge_gen1 (by norm_num) (by norm_num) (by norm_num) {nm}
    kg1w{H} {nm}_five
  refine ⟨κ, hκ, fun N hN => ?_⟩
  have := h N hN
  rwa [show (({U} : ℕ) : ℝ) / (({V} : ℕ) : ℝ) = ({U} : ℝ) / {V} by norm_num] at this

end Collatz""")
    print("\n".join(out))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Find and write a certificate for Collatz/KrasikovKL.lean (Krasikov-Lagarias difference form).

Usage: krasikov_kl.py K U V ROOT [--lib LIB] [--chunk C] [--per P] [--block L] [--qbits B]
                      [--iters I] [--check-only] [--big T]

Level K (residues mod 3^K, weights on the 3^(K-1) indices i, i <-> m = 3i + 2), exponent U/V.
With N = 3^(K-1), M2 = 3^(K-2), Q = 2^B and the largest integers

  A  <= Q 4^(-U/V),   B1 <= Q (3/4)^(U/V),   B3 <= Q (3/2)^(U/V)

(checked exactly: A^V 4^U <= Q^V, B1^V 4^U <= Q^V 3^U, B3^V 2^U <= Q^V 3^U), the weights come
from power iteration of the monotone map

  w_i -> (A w_y + [i = 0 mod 3] B1 aux(y/3) + [i = 2 mod 3] B3 aux(((2i+1) % N)/3)) / Q,
  y = (4i + 2) % N,  aux(u) = min(w_u, w_{u+M2}, w_{u+2 M2}),

which has spectral radius > 1 when U/V is below the optimum of the level. They are rounded
up to integers at the smallest scale for which every row holds exactly (checked here with
exact integer arithmetic). Files written below ROOT (namespace Collatz.KL{K}):

  Collatz/KL{K}/Table.lean       the weights: blocks of L entries, binary-tree block lookup
  Collatz/KL{K}/P{p}.lean        pieces of C rows checked by `decide +kernel`, P per module
  Collatz/KrasikovKL{K}.lean     the assembly and `card_reachesOne_ge_rpow_kl{K}`

With --lib LIB the module paths are LIB/KL{K}/... and LIB/KrasikovKL{K}.lean instead.

--big T (for levels whose files are not committed, .github/workflows/kl.yml): the blocks go to T
modules LIB/KL{K}/T{t}.lean as raw hexadecimal literals (`nat_lit 0x...`, about 3 times faster
to elaborate than decimal `OfNat` literals), imported by Table.lean, which keeps the tree, `W` and
`five`; nothing else changes. Without --big the output is that of the committed levels 14 and 15,
byte for byte.

Memory: about 55 bytes per weight (level 18, 1.3e8 weights: 6.9 GB peak, 5.5 minutes at 9/10 on one
core of a Ryzen 7950X).
"""
import argparse
import math
import os
import sys
import time

import numpy as np

sys.set_int_max_str_digits(0)

ap = argparse.ArgumentParser()
ap.add_argument("K", type=int)
ap.add_argument("U", type=int)
ap.add_argument("V", type=int)
ap.add_argument("ROOT")
ap.add_argument("--lib", default="Collatz")
ap.add_argument("--chunk", type=int, default=6561)
ap.add_argument("--per", type=int, default=27)
ap.add_argument("--block", type=int, default=729)
ap.add_argument("--qbits", type=int, default=28)
ap.add_argument("--iters", type=int, default=3000)
ap.add_argument("--check-only", action="store_true")
ap.add_argument("--big", type=int, default=0)
args = ap.parse_args()

K, U, V = args.K, args.U, args.V
assert K >= 3 and 0 < U < V
g = math.gcd(U, V)
assert g == 1, "give U/V in lowest terms"
N = 3 ** (K - 1)
M2 = 3 ** (K - 2)
Q = 2 ** args.qbits
log = lambda *a: print(*a, file=sys.stderr, flush=True)

# ---- coefficients (exact) ----
gam = U / V


def largest(c0, ok):
    c = c0 + 2
    while not ok(c):
        c -= 1
    assert not ok(c + 1)
    return c


QV = Q ** V
A = largest(math.floor(Q * 4.0 ** -gam), lambda a: a ** V * 4 ** U <= QV)
B1 = largest(math.floor(Q * 0.75 ** gam), lambda b: b ** V * 4 ** U <= QV * 3 ** U)
B3 = largest(math.floor(Q * 1.5 ** gam), lambda b: b ** V * 2 ** U <= QV * 3 ** U)
log(f"K={K} N={N} gamma={U}/{V}={gam:.6f} Q=2^{args.qbits} A={A} B1={B1} B3={B3}")

# ---- index maps ----
i = np.arange(N, dtype=np.int64)
y = (4 * i + 2) % N
r = i % 3
I1 = np.nonzero(r == 0)[0]
I3 = np.nonzero(r == 2)[0]
del i, r
u1 = y[I1] // 3
u3 = ((2 * I3 + 1) % N) // 3
a_, b1_, b3_ = A / Q, B1 / Q, B3 / Q


def F(w):
    # the same floating-point operations as `a_ * w[y]` etc., without full-size temporaries
    aux = np.minimum(np.minimum(w[:M2], w[M2:2 * M2]), w[2 * M2:])
    out = w[y]
    out *= a_
    out[I1] += b1_ * aux[u1]
    out[I3] += b3_ * aux[u3]
    return out


t0 = time.time()
w = np.ones(N)
qmin = 0.0
for it in range(args.iters):
    v = F(w)
    check = it % 100 == 99
    if check or it == args.iters - 1:
        q = v / w
    v /= v.max()
    w = v
    del v
    if check:
        qmin, qmax = q.min(), q.max()
        log(f"iter {it + 1}: qmin={qmin:.9f} qmax={qmax:.9f} ({time.time() - t0:.0f}s)")
        if qmin > 1.0 and (qmax - qmin) < 1e-3 * (qmin - 1.0):
            break
        if qmin <= 1.0 and qmax - qmin < 1e-9:
            break  # converged below 1: infeasible
        if it != args.iters - 1:
            del q
qmin = q.min()
if qmin <= 1.0:
    sys.exit(f"infeasible in floats: qmin={qmin:.9f} (exponent above the optimum?)")
log(f"margin qmin - 1 = {qmin - 1:.3e}; weight ratio max/min = {w.max() / w.min():.3f}")
del q


# ---- integer weights at the smallest scale that works ----
def exact_ok(wi):
    aux = np.minimum(np.minimum(wi[:M2], wi[M2:2 * M2]), wi[2 * M2:])
    rhs = wi[y]
    rhs *= A
    rhs[I1] += B1 * aux[u1]
    rhs[I3] += B3 * aux[u3]
    return bool(np.all(Q * wi <= rhs)) and bool(np.all(wi > 0))


wmin = w.min()
for S in range(4, 40):
    wi = None
    wi = np.ceil(w / wmin * 2.0 ** S).astype(np.int64)
    assert wi.max() < 2 ** 31 / 1.0 and wi.max() * Q * 4 < 2 ** 63
    if exact_ok(wi):
        break
else:
    sys.exit("no scale works")
WB = int(wi.max()).bit_length()
log(f"scale 2^{S}: weights in [{wi.min()}, {wi.max()}], {WB} bits; all {N} rows hold (exact)")
# independent re-check of every row with Python integers on a sample, and of the formulas
for t in list(range(0, N, max(1, N // 2000))) + [N - 1]:
    ww = [int(x) for x in (wi[t], wi[(4 * t + 2) % N])]
    yy = (4 * t + 2) % N
    au = lambda u: min(int(wi[u]), int(wi[u + M2]), int(wi[u + 2 * M2]))
    rhs = A * ww[1] + (B1 * au(yy // 3) if t % 3 == 0 else 0) + \
        (B3 * au(((2 * t + 1) % N) // 3) if t % 3 == 2 else 0)
    assert Q * ww[0] <= rhs
if args.check_only:
    sys.exit(0)
del w, y, I1, I3, u1, u3

# ---- Lean output ----
L, C, PER = args.block, args.chunk, args.per
assert N % L == 0 and N % C == 0
NB = N // L
NP = N // C
NMOD = (NP + PER - 1) // PER
LIB = args.lib
NS = f"Collatz.KL{K}"
MODP = f"{LIB}.KL{K}"
DIR = os.path.join(args.ROOT, *LIB.split("."), f"KL{K}")
os.makedirs(DIR, exist_ok=True)
CMD = f"scripts/krasikov_kl.py {K} {U} {V} . --lib {LIB} --chunk {C} --per {PER} --block {L} " \
      f"--qbits {args.qbits}" + (f" --big {args.big}" if args.big else "")
HDR = f"/-! Generated by `{CMD}`. Do not edit. -/\n"
ROW = f"klRow W {M2} {A} {B1} {B3} {Q}"


def write(path, text):
    with open(path, "w") as f:
        f.write(text)


out = ["import Collatz.KLDefs\n", f"""/-!
# The weights of `{LIB}/KrasikovKL{K}.lean`

Generated by `{CMD}`. Do not edit.

The {N} weights ({WB} bits each) are packed into {NB} blocks `b j` of {L} entries. The block
of index `j` is `t0_{NB} j`, found through a binary tree of small definitions, so that a lookup
only shifts one block.
-/
""", f"namespace {NS}\n"]


def blocks():
    """The blocks as integers: entry j of block b is bits j*WB .. (j+1)*WB - 1 of block b."""
    sh = np.arange(WB, dtype=np.int64)
    step = max(1, (1 << 20) // L)
    for b0 in range(0, NB, step):
        nb = min(step, NB - b0)
        bits = ((wi[b0 * L:(b0 + nb) * L, None] >> sh) & 1).astype(np.uint8).reshape(nb, L * WB)
        by = np.packbits(bits, axis=1, bitorder="little")
        for k in range(nb):
            yield b0 + k, int.from_bytes(by[k].tobytes(), "little")


def ref(lo, hi):
    return f"b{lo}" if hi - lo == 1 else f"(t{lo}_{hi} j)"


def tree(o, lo, hi):
    if hi - lo == 1:
        return
    mid = (lo + hi) // 2
    tree(o, lo, mid)
    tree(o, mid, hi)
    o.append(f"def t{lo}_{hi} (j : Nat) : Nat := cond (Nat.blt j {mid}) {ref(lo, mid)} "
             f"{ref(mid, hi)}\n")


if args.big:
    # the blocks of part t, with the subtree over them, in module T{t}; Table.lean imports them and
    # joins the T subtrees by a tree of its own (a module of many commands takes much memory)
    TP = args.big
    assert 1 <= TP <= NB
    tmods = [f"{MODP}.T{t:02d}" for t in range(TP)]
    out[0] = "import Collatz.KLDefs\n" + "".join(f"import {m}\n" for m in tmods)
    tb = [NB * t // TP for t in range(TP + 1)]
    gen = blocks()
    for t in range(TP):
        with open(os.path.join(DIR, f"T{t:02d}.lean"), "w") as f:
            f.write(f"/-! Blocks {tb[t]}..{tb[t + 1] - 1} of `{LIB}/KL{K}/Table.lean` "
                    f"({WB}-bit entries, raw literals) and their lookup tree. Generated by `{CMD}`. "
                    f"Do not edit. -/\n\nnamespace {NS}\n\n")
            for b in range(tb[t], tb[t + 1]):
                bb, val = next(gen)
                assert bb == b
                f.write(f"def b{b} : Nat := nat_lit 0x{val:x}\n")
            o = []
            tree(o, tb[t], tb[t + 1])
            f.write("\n" + "\n".join(o) + f"\nend {NS}\n")
    out[1] = out[1].replace("only shifts one block.\n", f"only shifts one block. The blocks and the subtrees over "
                            f"them are in the {TP} modules `{LIB}/KL{K}/T*.lean`.\n")

    def ptree(a, b):
        if b - a == 1:
            return
        m = (a + b) // 2
        ptree(a, m)
        ptree(m, b)
        out.append(f"def t{tb[a]}_{tb[b]} (j : Nat) : Nat := cond (Nat.blt j {tb[m]}) "
                   f"{ref(tb[a], tb[m])} {ref(tb[m], tb[b])}\n")

    ptree(0, TP)
else:
    for b, val in blocks():
        out.append(f"def b{b} : Nat := {val}\n")
    tree(out, 0, NB)
out.append(f"/-- The weight of index `i < {N}`. -/")
out.append(f"def W (i : Nat) : Nat := klTab ({ref(0, NB).replace('j', '(Nat.div i ' + str(L) + ')')}) "
           f"{WB} (Nat.mod i {L})\n")
out.append(f"theorem five : 0 < W (1 % (3 * {M2})) := by decide +kernel\n")
out.append(f"end {NS}\n")
write(os.path.join(DIR, "Table.lean"), "\n".join(out))
log(f"Table.lean: {os.path.getsize(os.path.join(DIR, 'Table.lean')) / 1e6:.1f} MB")


def chain(o, names, los, lens):
    """Append to `o` theorems joining consecutive ranges by `kallFrom_append` (a balanced
    tree, every node with its statement written out); return the name of the root."""
    if len(names) == 1:
        return names[0]
    h = len(names) // 2
    left = chain(o, names[:h], los[:h], lens[:h])
    right = chain(o, names[h:], los[h:], lens[h:])
    nm = f"r{los[0]}_{sum(lens)}"
    o.append(f"theorem {nm} : kallFrom ({ROW}) {los[0]} {sum(lens)} = true :=\n"
             f"  klAppend (lo := {los[0]}) (l1 := {sum(lens[:h])}) (l2 := {sum(lens[h:])}) {left} {right}\n")
    return nm


parts = []
for p in range(NMOD):
    js = list(range(p * PER, min(NP, (p + 1) * PER)))
    o = [f"import {MODP}.Table\n", HDR, f"namespace {NS}\n",
         "/- Checked one after the other, so that the kernel's intermediate numbers of the pieces",
         "do not stay alive together. -/",
         "set_option Elab.async false\n"]
    for j in js:
        o.append(f"theorem c{j} : kallFrom ({ROW}) {j * C} {C} = true := by")
        o.append("  decide +kernel\n")
    root = chain(o, [f"c{j}" for j in js], [j * C for j in js], [C] * len(js))
    parts.append((root, js[0] * C, len(js) * C))
    o.append(f"end {NS}\n")
    write(os.path.join(DIR, f"P{p:02d}.lean"), "\n".join(o))

asm = [f"import {MODP}.P{p:02d}" for p in range(NMOD)]
asm.append("import Collatz.KrasikovKL\n")
asm.append(f"""/-!
# At least `N^({U}/{V})` integers up to `N` reach 1 (Krasikov–Lagarias difference form, level {K})

The instance of `Collatz/KrasikovKL.lean` with weights on the {N} principal residues mod
`3^{K}` and exponent `{U}/{V} = {U / V:.6f}`: `Q = 2^{args.qbits}`, `A = {A}`, `B1 = {B1}`, `B3 = {B3}`.
The weights are in `{LIB}/KL{K}/Table.lean`; the {N} rows are checked by `decide +kernel` in
{NP} pieces of {C} rows, spread over the modules `{LIB}/KL{K}/P*.lean` (all generated by
`{CMD}`).
-/
""")
asm.append(f"namespace {NS}\n")
asm.append("open Collatz.KL\n")
asm.append(f"theorem coef : KLCoef {A} {B1} {B3} {Q} {U} {V} := by\n  unfold KLCoef\n  decide +kernel\n")
root = chain(asm, [x[0] for x in parts], [x[1] for x in parts], [x[2] for x in parts])
asm.append(f"theorem cert : KLCert W {M2} {A} {B1} {B3} {Q} :=")
asm.append(f"  klCert_of_kall {root}\n")
asm.append(f"end {NS}\n")
asm.append("namespace Collatz\n")
asm.append("open Finset\n")
asm.append(f"""open Classical in
/-- **At least `κ N^({U}/{V})` integers `n ≤ N` reach `1`** (`{U}/{V} ≈ {U / V:.6f}`), from a
certificate of the Krasikov–Lagarias difference inequalities at level {K} (weights mod `3^{K}`). -/
theorem card_reachesOne_ge_rpow_kl{K} :
    ∃ κ : ℝ, 0 < κ ∧ ∀ N : ℕ, 5 ≤ N →
      κ * (N : ℝ) ^ (({U} : ℝ) / {V}) ≤ (((range (N + 1)).filter ReachesOne).card : ℝ) := by
  obtain ⟨κ, hκ, h⟩ := KL.card_reachesOne_ge_kl (by norm_num) (by norm_num) (by norm_num)
    KL{K}.cert KL{K}.coef KL{K}.five
  refine ⟨κ, hκ, fun N hN => ?_⟩
  have := h N hN
  rwa [show (({U} : ℕ) : ℝ) / (({V} : ℕ) : ℝ) = ({U} : ℝ) / {V} by norm_num] at this

end Collatz
""")
write(os.path.join(args.ROOT, *LIB.split("."), f"KrasikovKL{K}.lean"), "\n".join(asm))
log(f"{NB} blocks, {NP} pieces in {NMOD} modules")

#!/usr/bin/env python3
"""Generate the Lean modules of a kernel-run Applegate-Lagarias check (Collatz/LongStopAL.lean).

Input: the prefix tree printed by `TREE="W0 mmax" ./al_vec P Q D split Lmax Tbig 1`
(scripts/al_vec.c), optionally xz-compressed:
    S <r> <m>                       the class r mod 3^m is split into its three children
    L <r> <m> <ok> <work> <T_1>,... a leaf: chunk theorem with per-level bands T_w

Output (under OUT/ALGen/<tag>/, module prefix ALGen.<tag>):
    K<i>.lean  "chunk modules" (no Mathlib): for a run of consecutive subtrees (in DFS order) whose
               total kernel work is at most BUDGET steps, one `decide +kernel` theorem per leaf.
    A<i>.lean  "assembly modules": `chunk_sound'` turns each leaf into `Covered P Q r (3^m)` and
               `covered_split` combines the inner nodes, one module per subtree of at most FANIN
               imported modules.
    Final.lean `long_stopping_AL_<P>_<Q>` and its axiom audit; when `2P <= Q`, also the paper-form
               corollary `long_stopping_AL_<P>_<Q>_paper` (Collatz/LongStopALCor.lean, which Final
               imports; plus `_paper_num` for 14/29, 15/31, 28/59, 31/64, 20/41,
               22/45, 24/49, 26/53 and 1/2, the last with the exact constants 2 / log (4/3) and
               3 / log (4/3)), each with its own audit.
    modules.txt  one line per module: `<name> <estimated kernel steps> <imports...>` in dependency
               order (all K modules first), for the CI shards and the assembly.

The generation is deterministic. Hints only steer the kernel search: a wrong hint makes a
`decide +kernel` fail, never succeed (Collatz.LSA.chunk_sound holds for all hints).

usage: gen_al.py [--form module|classic] [--checker 1|2] TREE P Q OUT TAG [BUDGET] [FANIN]
       gen_al.py [--form module|classic] --checker 3|4|5 [--group N] [--costs COSTS] [--cert CERT]
                 [--only LIST | --leaves LIST] [--partial] TREE P Q OUT TAG [BUDGET] [FANIN]

--form module (the default) writes every generated file as a Lean `module` (module system): the
library modules are `public import`ed, the generated modules are imported privately (plain
`import`), and the declarations are public (`public section`), so their statements are exported and
their proofs stay in the private part (`.olean.private`) of the olean. An assembly module imports
its chunk modules privately, so Final, which imports the assembly modules, loads no chunk olean at
all; it still sees the axioms of the chunk proofs (Lean stores the axioms of every exported
declaration in the olean). The library closure must be in module form
(scripts/lean_modularize.py). --form classic writes the files of earlier versions of this script
(plain `import`, no module system), byte for byte.

--checker 2 (the default) emits `V2.chunk` theorems (Collatz/LSA/V2.lean, soundness in
Collatz/LongStopAL2.lean): the same search, about 2.8 times faster in the kernel. --checker 1 emits
the original `chunk` (Collatz/LSA/Basic.lean); its K and A modules are byte-identical to those of
earlier versions of this script, so modules and caches of checks made with it stay valid (Final
only gained the import of Collatz.LongStopALCor and the paper-form corollaries after the unchanged
`long_stopping_AL_<P>_<Q>` and its audit).

--checker 3 emits `V3.chunkN` theorems (Collatz/LSA/V3.lean, soundness `V3.chunkN_sound'` in
Collatz/LongStopAL3.lean): the version 2 search restricted, at every edge, to the frontier entries
selected by a certificate (bit masks printed by scripts/al_cert.c, `C r m ...` lines in CERT,
optionally xz-compressed), encoded as one number (`cert_number`; about 4 times smaller oleans than
a `CT` term). Blocks and modules are packed by the version 3 cost of a leaf,
`v3steps + SCAN3 * scan + LEAF3` (from the heads `C r m v2steps v3steps scan` of
`al_cert P Q H cost`, file COSTS, or of CERT when COSTS is not given; v2steps must equal the leaf's `work`), so BUDGET is in these units; an assembly module also
holds at most NODES3 classes. The packing depends only on TREE, the costs, BUDGET and FANIN, so a
run can generate the assembly from COSTS alone (no CERT: no chunk modules are written) and each
chunk job the chunk modules of its own shard:
  --leaves LIST  print the `L` lines of the leaves of the chunk modules named in LIST (one module
                 name per line, as in modules.txt), the input of al_cert for these modules; nothing
                 is written;
  --only LIST    write only the chunk modules named in LIST (certificates needed for their leaves
                 only), no assembly and no modules.txt.
Without --only, leaves without a certificate are an error, unless --partial: then only the chunk
modules all of whose leaves have one are written (for benchmarks; no assembly).

--checker 4 is checker 3 (the same costs, certificates, packing into chunk modules and shards, the
same options) with compact theorems (Collatz/LSA/V4.lean, soundness in Collatz/LongStopAL4.lean).
Every block is cut into its maximal subtrees ("units") with at most N leaves (--group, default
GROUP4); a unit `r mod 3^m` gets one chunk theorem `V4.Ok P Q r m`, proved by
`V4.ok_intro x (by decide +kernel)`, where `x` (`block_number`) describes the unit: its shape and,
for every leaf, its bands (`pack_bands`) and checker 3 certificate. `V4.blk` checks each leaf with
`V4.chunkR`, i.e. `V3.chunkN` with the arguments of checker 3. The statement holds no list and no
certificate, so the assembly does not repeat them: a unit is `V4.ok_sound k_m_r`, and an assembly
module states only its root and every NAME4-th level of splits as theorems (the rest inline).

--checker 5 (Collatz/LSA/V5.lean, soundness in Collatz/LongStopAL5.lean) checks every leaf with its
own certificate, one bit stream (`al_cert P Q H x7`, lines `C r m ... | 0x<stream>`, as CERT; the
costs from `al_cert P Q H x7cost` or from CERT): about 0.45 times the kernel time of checker 4 for
the same leaves. One chunk theorem per leaf (grouping leaves makes the kernel slower):
`V5.Ok P Q r m`, proved by `V5.ok_intro n (by decide +kernel)` with the stream `n`. Blocks,
chunk modules and shards are packed as for checker 4 (the same options, --group excepted), by the
checker 5 cost of a leaf (`cost5`, in the units of checker 4: about the same `lean -o` time per
unit; default BUDGET BUDGET5, about 1.8 min per chunk module on a GitHub runner); the assembly is
that of checker 4 with units of one leaf (`V5.ok_sound k_m_r`).
"""
import io
import lzma
from array import array
import os
import struct
import sys

F = 64  # chain fuel, as in Collatz/LongStopAL.lean
# checker 3: the cost of a leaf is v3steps + SCAN3 * scan + LEAF3 (fitted to `lean -o` times of 72
# sampled 15/31 modules: about 1.4e-5 s per unit on one core of a Ryzen 9 9950X, plus about 27000
# units per module, which al.yml adds as AL3_MODCOST)
SCAN3 = 2
LEAF3 = 0
FUEL4 = 64  # checker 4: the fuel (maximal depth) of `V4.blk` (fixed in `V4.Ok`, as F = 64)
# checker 4: at most GROUP4 leaves per chunk theorem (default; option --group). A theorem with more
# leaves takes less .olean space, but more kernel time: the kernel's caches grow within one
# declaration (28/59 sample, `lean -o` time relative to one leaf per theorem: 4 leaves +12%,
# 8 leaves +22%, 16 leaves +33%, whole blocks +70% and up to 6 GB RSS)
GROUP4 = 8
# checker 5: the cost of a leaf (al_cert x7cost heads: entries read, processed, chain nodes read),
# in the units of checkers 3 and 4, i.e. about the same `lean -o` time per unit as checker 4. Fitted
# to `lean -o` times of 49 sampled 28/59 chunk modules (each run together with its checker 4 twin
# of the same leaves, Ryzen 9 9950X): checker 4 about 11.1 us per unit + 1.0 s per module, checker 5
# about 14.7 us per entry + 10.2 us per chain node + 0.7 s per module (R^2 = 0.98; processed entries
# and the number of leaves add nothing significant). On a GitHub runner checker 4 takes about
# 27.3 us per unit, so BUDGET5 = 4e6 units is about 1.8 min per chunk module there.
ENT5, PROC5, NODE5, LEAF5 = 1.33, 0.0, 0.92, 0.0
BUDGET5 = 4_000_000  # checker 5: the default BUDGET
NAME4 = 4  # checker 4: assembly declarations at every NAME4-th level of a region
NODES3 = 25000  # checker 3: at most this many classes (leaves and splits) per assembly module
# (a 15/31 assembly module of 36697 classes took 133 s and 9.8 GB RSS in `lean -o`, of which about
# 7 GB is also used by one of 2893 classes: mostly the imported library)


# Memory: 24/49 has 13.5 million leaves and 6.7 million splits, 26/53 about twice as many, and a
# runner has 16 GB. A class `r mod 3^m` (0 <= r < 3^m) is therefore the single integer `3^m + r`
# (`code`; a tuple of two ints takes about 100 bytes more), and a leaf's value is one bytes object
# (`leafval`: work, version 3 cost and the bands as 16-bit words; a list of int objects takes about
# 1 KB per leaf).
PW = [3 ** i for i in range(256)]


def code(r, m):
    return PW[m] + r


def level(v):  # the m of the class v = 3^m + r, 3^m <= v < 2 * 3^m
    m = int((v.bit_length() - 1) * 0.6309297535714574)
    while PW[m + 1] <= v:
        m += 1
    while PW[m] > v:
        m -= 1
    return m


def rm(v):
    m = level(v)
    return v - PW[m], m


def leafval(work, cost, ts):  # cost -1: not known yet
    for tc in ("H", "q"):
        try:
            return tc.encode() + struct.pack("<qq", work, cost) + array(tc, ts).tobytes()
        except OverflowError:
            pass
    sys.exit(f"a band out of range: {ts}")


def lwork(e):
    return struct.unpack_from("<q", e, 1)[0]


def lcost(e):
    return struct.unpack_from("<q", e, 9)[0]


def lbands(e):
    return array(chr(e[0]), e[17:])


def read_tree(path):
    op = lzma.open if path.endswith(".xz") else open
    S, L = set(), {}
    with op(path, "rt") as f:
        for line in f:
            if line.startswith("S "):
                _, r, m = line.split()
                r, m = int(r), int(m)
                if not 0 <= r < PW[m]:
                    sys.exit(f"class {r} {m}: not 0 <= r < 3^m")
                S.add(code(r, m))
            elif line.startswith("L "):
                t = line.split()
                r, m, ok, work = int(t[1]), int(t[2]), int(t[3]), int(t[4])
                if ok != 1:
                    sys.exit(f"leaf {r} {m} failed in the C mirror")
                if not 0 <= r < PW[m]:
                    sys.exit(f"class {r} {m}: not 0 <= r < 3^m")
                ts = [int(x) for x in t[5].strip(",").split(",")]
                while len(ts) > 1 and ts[-1] == 0 and ts[-2] == 0:
                    ts.pop()
                L[code(r, m)] = leafval(work, -1, ts)
            elif line.startswith("# done") and " fail=0 " not in line:
                sys.exit("the tree run reported failures: " + line.strip())
    return S, L


def read_cert(path):
    """`C r m v2 v3 scan | pm_1 ... | tree` lines -> {code(r, m): the certificate number of `V3.chunkN`}."""
    op = lzma.open if path.endswith(".xz") else open
    C = {}
    with op(path, "rt") as f:
        for line in f:
            if not line.startswith("C "):
                continue
            head, pm, tree = line.split("|")
            t = head.split()
            C[code(int(t[1]), int(t[2]))] = cert_number(pm.split(), tree.split())
    return C


def read_cert5(path):
    """`C r m ... | 0x<stream>` lines (`al_cert P Q H x7`) -> {code(r, m): the stream of `V5.chunkR`}."""
    op = lzma.open if path.endswith(".xz") else open
    C = {}
    with op(path, "rt") as f:
        for line in f:
            if not line.startswith("C "):
                continue
            head, n = line.split("|")
            t = head.split()
            C[code(int(t[1]), int(t[2]))] = int(n, 16)
    return C


def cost5(t):
    """Checker 5: the estimated cost of a leaf from the head `C r m v2 v3 scan ent proc nodes bits`
    of `al_cert P Q H x7cost` (or `x7`)."""
    if len(t) < 10:
        sys.exit("checker 5 needs the costs of `al_cert P Q H x7cost` (C heads with 10 fields)")
    ent, proc, nodes = int(t[6]), int(t[7]), int(t[8])
    return round(ENT5 * ent + PROC5 * proc + NODE5 * nodes + LEAF5)


class Bits:
    """A bit string, least significant bit first (Collatz/LSA/V3.lean, `chunkN`)."""

    def __init__(self):
        self.v, self.n = 0, 0

    def put(self, v, k):
        assert 0 <= v < 1 << k
        self.v |= v << self.n
        self.n += k

    def field(self, v):  # b (5 bits), w = bit length of v (b bits), v (w bits)
        w = v.bit_length()
        b = w.bit_length()
        assert b < 32
        self.put(b, 5)
        self.put(w, b)
        self.put(v, w)


def cert_number(pm, tok):
    """Descent masks and preorder tree tokens `N m0 s0 m1 s1 m2 s2` / `L` -> `V3.chunkN`'s number:
    the field of the tree, then one field per descent mask."""
    pos = 0

    def tree():  # 0 for a leaf; bit 1, fields m0 m1 m2 c0 c1 c2 for a node
        nonlocal pos
        t = tok[pos]
        pos += 1
        if t == "L":
            return 0
        assert t == "N", t
        ms, cs = [], []
        for _ in range(3):
            ms.append(int(tok[pos], 16))
            pos += 1
            cs.append(tree())
        b = Bits()
        b.put(1, 1)
        for x in ms + cs:
            b.field(x)
        return b.v

    b = Bits()
    b.field(tree() if tok else 0)
    assert pos == len(tok)
    for m in pm:
        b.field(int(m, 16))
    return b.v


def pack_bands(ts):
    """The bands `T_0, T_1, ...` -> `V4.chunkR`'s `T`: the 12-bit digits `T_i + 1`, least
    significant first (`V4.tl` stops at the first digit 0, with fuel 1024)."""
    assert len(ts) <= 1024
    v = 0
    for i, t in enumerate(ts):
        assert 0 <= t < 4095, t
        v |= (t + 1) << (12 * i)
    return v


def read_costs(path, L, checker=3):
    """`C r m v2 v3 scan ...` heads (al_cert, with or without `cost`): the version 3 cost of each
    leaf goes into its `L` value (no separate dictionary, to save memory). The v2steps of a head
    must equal the work of the leaf; heads of other classes are ignored, and every leaf must get a
    cost."""
    op = lzma.open if path.endswith(".xz") else open
    with op(path, "rt") as f:
        for line in f:
            if not line.startswith("C "):
                continue
            t = line.split("|", 1)[0].split()
            v = code(int(t[1]), int(t[2]))
            e = L.get(v)
            if e is None:
                continue
            if int(t[3]) != lwork(e):
                sys.exit(f"leaf {rm(v)}: v2steps {int(t[3])} of the costs differs from its work "
                         f"{lwork(e)}")
            c = cost5(t) if checker == 5 else int(t[4]) + SCAN3 * int(t[5]) + LEAF3
            L[v] = e[:9] + struct.pack("<q", c) + e[17:]
    for v, e in L.items():
        if lcost(e) < 0:
            sys.exit(f"leaf {rm(v)} has no version 3 cost")


def read_list(path):
    with open(path) as f:
        return [x.split()[0] for x in f if x.strip()]


def main():
    argv = sys.argv[1:]
    checker, certf, partial, costf, onlyf, leavesf = 2, None, False, None, None, None
    group, form = GROUP4, "module"
    while argv[:1] in (["--checker"], ["--cert"], ["--partial"], ["--costs"], ["--only"],
                       ["--leaves"], ["--group"], ["--form"]):
        if argv[0] == "--partial":
            partial = True
            argv = argv[1:]
            continue
        if argv[0] == "--checker":
            checker = int(argv[1])
        elif argv[0] == "--cert":
            certf = argv[1]
        elif argv[0] == "--costs":
            costf = argv[1]
        elif argv[0] == "--only":
            onlyf = argv[1]
        elif argv[0] == "--group":
            group = int(argv[1])
        elif argv[0] == "--form":
            form = argv[1]
        else:
            leavesf = argv[1]
        argv = argv[2:]
    if checker not in (1, 2, 3, 4, 5):
        sys.exit("--checker must be 1, 2, 3, 4 or 5")
    if form not in ("module", "classic"):
        sys.exit("--form must be module or classic")
    modsys = form == "module"
    # certificate checkers (4: checker 3 with compact statements; 5: its own certificates, packed
    # and assembled as checker 4 with one leaf per unit)
    c3 = checker in (3, 4, 5)
    if not c3 and (certf or costf or onlyf or leavesf or partial):
        sys.exit("--cert, --costs, --only, --leaves and --partial are only used with --checker 3, 4, 5")
    if group != GROUP4 and checker != 4:
        sys.exit("--group is only used with --checker 4")
    if checker == 5:  # one leaf per chunk theorem
        group = 1
    if c3 and not (certf or costf):
        sys.exit(f"--checker {checker} needs --costs or --cert")
    if (onlyf and leavesf) or ((onlyf or partial) and not certf) or (leavesf and partial):
        sys.exit("--only needs --cert; --leaves excludes --only and --partial")
    tree, P, Q, out, tag = argv[0], int(argv[1]), int(argv[2]), argv[3], argv[4]
    budget = int(argv[5]) if len(argv) > 5 else (BUDGET5 if checker == 5 else 2_000_000)
    fanin = int(argv[6]) if len(argv) > 6 else 1000
    # the kernel checker: module of the definitions, its prefix in the statements, soundness
    kmod, kpre, smod = {1: ("Collatz.LSA.Basic", "", "Collatz.LongStopAL"),
                        2: ("Collatz.LSA.V2", "V2.", "Collatz.LongStopAL2"),
                        3: ("Collatz.LSA.V3", "V3.", "Collatz.LongStopAL3"),
                        4: ("Collatz.LSA.V4", "V4.", "Collatz.LongStopAL4"),
                        5: ("Collatz.LSA.V5", "V5.", "Collatz.LongStopAL5")}[checker]
    if checker == 4 and F != 64:
        sys.exit("checker 4: V4.Ok fixes the chain fuel 64")
    S, L = read_tree(tree)
    cert = (read_cert5 if checker == 5 else read_cert)(certf) if certf and not leavesf else None
    if c3:
        read_costs(costf or certf, L, checker)
    P3 = [3 ** i for i in range(64)]

    def children(v):  # 3^(m+1) + r + j 3^m = v + (2 + j) 3^m
        p = PW[level(v)]
        b = v + 2 * p
        return [b, b + p, b + 2 * p]

    # check that the tree is a complete ternary prefix tree over the roots 1, 2 mod 3
    # work, size (number of classes in the subtree), nleaf (number of leaves, checker 4, capped at
    # group + 1): stored for the splits only, a leaf's are computed (W, SZ, NL), to save memory
    work, size, nleaf = {}, {}, {}
    nseen = 0

    def W(v):
        e = L.get(v)
        if e is not None:
            return lcost(e) if c3 else lwork(e) + 1
        return work[v]

    def SZ(v):
        return 1 if v in L else size[v]

    def NL(v):
        return 1 if v in L else nleaf[v]

    def walk(node):  # post-order, iterative
        nonlocal nseen
        stack = [(node, False)]
        while stack:
            v, done = stack.pop()
            if v in L:
                nseen += 1
                continue
            if v not in S:
                sys.exit(f"class {rm(v)} is neither split nor a leaf")
            if done:
                nseen += 1
                cs = children(v)
                work[v] = sum(W(c) for c in cs)
                if checker == 3:  # checker 4 recomputes `size` over the blocks
                    size[v] = 1 + sum(SZ(c) for c in cs)
                if checker in (4, 5):  # only compared with `group` (units)
                    nleaf[v] = min(group + 1, sum(NL(c) for c in cs))
            else:
                stack.append((v, True))
                stack.extend((c, False) for c in reversed(children(v)))

    roots = [code(1, 1), code(2, 1)]
    for v in roots:
        walk(v)
    if nseen != len(S) + len(L):
        sys.exit("the tree has classes outside the subtrees of 1 and 2 mod 3")
    # every split was visited once, so the keys of `work` are exactly the splits: drop the set
    S = work

    # maximal subtrees with work <= budget, in DFS order; inner nodes above them
    blocks, inner = [], []

    def cut(v):
        if v in L or work[v] <= budget:
            blocks.append(v)
            return
        inner.append(v)
        for c in children(v):
            cut(c)

    for v in roots:
        cut(v)

    # pack consecutive blocks into chunk modules
    kmods, cur, cw = [], [], 0
    for b in blocks:
        if cur and cw + W(b) > budget:
            kmods.append(cur)
            cur, cw = [], 0
        cur.append(b)
        cw += W(b)
    if cur:
        kmods.append(cur)
    pre = f"ALGen.{tag}"
    d = os.path.join(out, "ALGen", tag)
    os.makedirs(d, exist_ok=True)
    opts = ("set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
            "set_option Elab.async false\nset_option linter.all false\n\n")
    head = opts + ("public section\n\n" if modsys else "") + "namespace Collatz.LSA\n\n"
    tail = "end Collatz.LSA\n" + ("\nend\n" if modsys else "")

    def import_lines(lib, gen):
        """The import lines of a generated file: the library modules `lib` (public in a module,
        their declarations appear in the statements) and the generated modules `gen` (private in a
        module: only the proofs use them, so importers of this file do not load them)."""
        if not modsys:
            return "".join(f"import {x}\n" for x in lib + gen)
        return ("module\n\n" + "".join(f"public import {x}\n" for x in lib)
                + "".join(f"import {x}\n" for x in gen))
    listing = []

    def name(v):
        r, m = rm(v)
        return f"c_{m}_{r}"

    def digits(r, m):
        ds = []
        for _ in range(m):
            ds.append(r % 3)
            r //= 3
        return ds

    def emit_split(f, v):
        r, m = rm(v)
        a, b, c = (name(x) for x in children(v))
        f.write(f"theorem {name(v)} : Covered {P} {Q} {r} {P3[m]} :=\n"
                f"  covered_split (P := {P}) (Q := {Q}) (r := {r}) (M := {P3[m]}) {a} {b} {c}\n\n")

    def leaves_below(b):
        stack, out = [b], []
        while stack:
            v = stack.pop()
            if v in S:
                stack.extend(children(v))
            else:
                out.append(v)
        return out

    def units(b):
        """Checker 4: the roots of the chunk theorems of the block `b` (DFS order): its maximal
        subtrees with at most `group` leaves."""
        if checker not in (4, 5):
            return [b]
        out, stack = [], [b]
        while stack:
            v = stack.pop()
            if NL(v) <= group:
                out.append(v)
            else:
                stack.extend(reversed(children(v)))
        return out

    def witness(x):
        """`x` as a Lean term: a numeral, or `V4.join` of 32768-bit digits when it is long."""
        if x < 1 << 32768:
            return hex(x)
        cs = []
        while x:
            cs.append(hex(x & ((1 << 32768) - 1)))
            x >>= 32768
        return "(V4.join [" + ", ".join(cs) + "])"

    def block_number(b):
        """The subtree below the block root `b` -> `V4.blk`'s number: a leaf is the bit 0 and the
        fields of its bands (`pack_bands`) and certificate, a split the bit 1 and the fields of the
        numbers of its three children."""
        def rec(v, depth):
            if depth >= FUEL4:
                sys.exit(f"block {rm(b)}: deeper than the fuel {FUEL4}")
            x = Bits()
            if v in S:
                x.put(1, 1)
                for c in children(v):
                    x.field(rec(c, depth + 1))
            else:
                x.put(0, 1)
                x.field(pack_bands(lbands(L[v])))
                x.field(cert[v])
            return x.v
        return rec(b, 0)

    kof = {}  # block root -> chunk module holding its leaves
    if leavesf:  # the leaf lines of the named chunk modules, in module and DFS order
        want = set(read_list(leavesf))
        for i, mod in enumerate(kmods):
            if f"{pre}.K{i:05d}" in want:
                for b in mod:
                    stack = [b]
                    while stack:
                        v = stack.pop()
                        if v in S:
                            stack.extend(reversed(children(v)))
                        else:
                            r, m = rm(v)
                            print(f"L {r} {m} 1 {lwork(L[v])} {','.join(map(str, lbands(L[v])))}")
        return
    want = set(read_list(onlyf)) if onlyf else None
    if want is not None and not want <= {f"{pre}.K{i:05d}" for i in range(len(kmods))}:
        sys.exit("--only names a module that is not a chunk module")
    if c3 and cert is None:  # assembly only: the chunk modules come from --only runs
        for i, mod in enumerate(kmods):
            kname = f"{pre}.K{i:05d}"  # one string per module, not per unit
            for b in mod:
                for u in units(b):
                    kof[u] = kname
            listing.append((kname, sum(W(b) for b in mod), [kmod]))
    skipped = 0
    for i, mod in enumerate(kmods if not c3 or cert is not None else []):
        mn = f"K{i:05d}"
        if want is not None:
            if f"{pre}.{mn}" not in want:
                continue
            if any(v not in cert for b in mod for v in leaves_below(b)):
                sys.exit(f"chunk module {mn}: a leaf has no certificate")
        elif c3 and any(v not in cert for b in mod for v in leaves_below(b)):
            if not partial:
                sys.exit(f"chunk module {mn}: a leaf has no certificate")
            skipped += 1
            continue
        kname = f"{pre}.{mn}"
        with open(os.path.join(d, mn + ".lean"), "w") as f:
            f.write(import_lines([kmod], []) + "\n" + head)
            for b in mod:
                if checker == 4:  # one theorem per unit (subtree) of the block
                    for u in units(b):
                        r, m = rm(u)
                        f.write(f"theorem k_{m}_{r} : V4.Ok {P} {Q} {r} {m} :=\n"
                                f"  V4.ok_intro {witness(block_number(u))} (by decide +kernel)\n")
                        kof[u] = kname
                    continue
                if checker == 5:  # one theorem per leaf
                    for u in units(b):
                        r, m = rm(u)
                        f.write(f"theorem k_{m}_{r} : V5.Ok {P} {Q} {r} {m} :=\n"
                                f"  V5.ok_intro {witness(cert[u])} (by decide +kernel)\n")
                        kof[u] = kname
                    continue
                stack = [b]
                while stack:
                    v = stack.pop()
                    if v in S:
                        stack.extend(reversed(children(v)))
                        continue
                    r, m = rm(v)
                    ds = digits(r, m)
                    js = ",".join(map(str, ds[1:]))
                    ts = ",".join(map(str, lbands(L[v])))
                    if checker == 3:
                        f.write(f"theorem k_{m}_{r} : V3.chunkN {P} {Q} {F} {ds[0]} [{js}] [{ts}] "
                                f"{hex(cert[v])} = true := by\n  decide +kernel\n")
                    else:
                        f.write(f"theorem k_{m}_{r} : {kpre}chunk {P} {Q} {F} {ds[0]} [{js}] [{ts}] = true := by\n"
                                f"  decide +kernel\n")
                kof[b] = kname
            f.write(tail)
        listing.append((f"{pre}.{mn}", sum(W(b) for b in mod), [kmod]))
    if want is not None:
        print(f"{len(listing)} chunk modules written", file=sys.stderr)
        return
    if skipped:
        with open(os.path.join(d, "modules.txt"), "w") as f:
            for n, w, imps in listing:
                f.write(f"{n} {w} {' '.join(imps)}\n")
        print(f"partial: {len(listing)} chunk modules written, {skipped} without certificates, "
              f"no assembly", file=sys.stderr)
        return

    def emit_leaf(f, v):
        r, m = rm(v)
        ds = digits(r, m)
        f.write(f"theorem {name(v)} : Covered {P} {Q} {r} {P3[m]} :=\n"
                f"  {kpre}chunk{'N' if checker == 3 else ''}_sound' (Or.{'inl' if ds[0] == 1 else 'inr'} rfl) "
                f"rfl k_{m}_{r}\n\n")

    # assembly modules: a subtree of the inner nodes above the blocks, together with the blocks
    # below it (leaf conversions and the splits inside the blocks), importing at most `fanin`
    # modules (chunk modules of its blocks, assembly modules of sub-subtrees)
    blockset = set(kof)
    home = {}  # node -> assembly module defining c(node)

    def frontier(v):  # (blocks, already assembled nodes) at the bottom of the region of v
        bl, done, stack = [], [], [v]
        while stack:
            x = stack.pop()
            if x in home:
                done.append(x)
            elif x in blockset:
                bl.append(x)
            else:
                stack.extend(children(x))
        return bl, done

    amods = []
    # the classes of the assembly modules: checker 4 has one per block (its root), not the leaves
    # and splits inside it
    aleaf = blockset if checker in (4, 5) else L
    if checker in (4, 5):
        size = {}
        stack = [(v, False) for v in roots]
        while stack:
            x, exp = stack.pop()
            if x in blockset:
                size[x] = 1
            elif exp:
                size[x] = 1 + sum(size[c] for c in children(x))
            else:
                stack.append((x, True))
                stack.extend((c, False) for c in children(x))

    def emit_region4(f, v, nodes):
        """Checker 4: the classes `nodes` (post-order) of the region of `v` as few declarations:
        a theorem for `v` and for the splits at depths divisible by NAME4 below it; the other
        classes are proved inline (each declaration costs about 470 bytes of .olean)."""
        depth, named = {v: 0}, set()
        for x in reversed(nodes):  # parents before children
            if x == v or (x not in aleaf and depth[x] % NAME4 == 0):
                named.add(x)
            if x not in aleaf:
                for c in children(x):
                    depth[c] = depth[x] + 1

        def term(x, top):
            if x in home or (x in named and not top):
                return name(x)
            r, m = rm(x)
            if x in aleaf:
                return f"{kpre}ok_sound k_{m}_{r}"
            a, b, c = (term(y, False) for y in children(x))
            return (f"covered_split (P := {P}) (Q := {Q}) (r := {r}) (M := {P3[m]})\n    ({a})\n"
                    f"    ({b})\n    ({c})")

        for x in nodes:
            if x in named:
                r, m = rm(x)
                f.write(f"theorem {name(x)} : Covered {P} {Q} {r} {P3[m]} :=\n  {term(x, True)}\n\n")

    def assemble(v):
        if v in home:
            return
        bl, done = frontier(v)
        big = c3 and SZ(v) - sum(SZ(x) for x in done) > NODES3
        if (len({kof[b] for b in bl}) + len({home[x] for x in done}) > fanin or big) \
                and v not in blockset:
            for c in children(v):
                assemble(c)
            if c3:  # the inner nodes above the bottom modules go into Final
                return
            bl, done = frontier(v)
        mn = f"A{len(amods):05d}"
        imports = sorted({kof[b] for b in bl} | {home[x] for x in done})
        nodes = []  # post-order over the region (children before parents)
        stack = [(v, False)]
        while stack:
            x, exp = stack.pop()
            if x in home:
                continue
            if x in aleaf:
                nodes.append(x)
                continue
            if exp:
                nodes.append(x)
            else:
                stack.append((x, True))
                stack.extend((c, False) for c in reversed(children(x)))
        with open(os.path.join(d, mn + ".lean"), "w") as f:
            f.write(import_lines([smod], imports) + "\n" + head)
            if checker in (4, 5):
                emit_region4(f, v, nodes)
            else:
                for x in nodes:
                    (emit_leaf if x in aleaf else emit_split)(f, x)
            f.write(tail)
        hname = f"{pre}.{mn}"  # one string per module, not per class
        for x in nodes:
            home[x] = hname
        amods.append((f"{pre}.{mn}", len(nodes), [smod] + imports))

    for v in roots:
        assemble(v)
    listing.extend(amods)
    # checkers 3, 4: the inner nodes not in an assembly module (few, above the bottom modules) are
    # proved in Final itself, so only one module imports all K and A oleans (each such import reads
    # all of them: 15/31 has about 18 GB of K and A oleans, more than a runner's memory)
    top = []
    if c3:
        stack = [(v, False) for v in reversed(roots)]
        while stack:
            x, exp = stack.pop()
            if x in home:
                continue
            if exp:
                top.append(x)
            else:
                stack.append((x, True))
                stack.extend((c, False) for c in reversed(children(x)))
        if any(x in L for x in top):
            sys.exit("a leaf outside the assembly modules")
        fin = sorted({home[c] for x in top for c in children(x) if c in home}
                     | {home[v] for v in roots if v in home}) + [smod]
    else:
        fin = sorted({home[v] for v in roots})
    # the paper-form corollaries (Collatz/LongStopALCor.lean): no additive constant, T-steps and
    # standard steps; `al_paper` needs `0 < Q` and `2P <= Q` (true for every ratio run so far; for
    # P/Q > 1/2 nothing is emitted, `al_paper_T` would need its `γ log 31 < 67` side condition),
    # numeric forms for known ratios
    paper, paper_audit, extra = "", "", []
    if 0 < Q and 2 * P <= Q:
        paper = f"""
/-- Paper form (Applegate–Lagarias 2003, Thm 1.1): infinitely many `n` have finite total stopping
time `σ_T(n) > γ log n` in `T`-steps, `γ = {Q}/({Q} log 2 - {P} log 3)`, and `σ(n) > γ_C log n` in
standard steps, `γ_C = {P + Q}/({Q} log 2 - {P} log 3)`; no additive constant. -/
theorem long_stopping_AL_{P}_{Q}_paper :
    {{n : ℕ | ∃ t, IsTotalStopT n t ∧ alGamma {P} {Q} * Real.log n < t}}.Infinite ∧
      {{n : ℕ | ∃ t, IsTotalStop n t ∧ alGammaC {P} {Q} * Real.log n < t}}.Infinite :=
  al_paper (units_of_covered c_1_1 c_1_2) (by norm_num) (by norm_num)
"""
        extra.append(f"long_stopping_AL_{P}_{Q}_paper")
        num = {(14, 29): ("6.14316", "9.10882"), (15, 31): ("6.18962", "9.18460"),
               (28, 59): ("5.82167", "8.58450"), (31, 64): ("6.21091", "9.21932"),
               (20, 41): ("6.35975", "9.46207"), (22, 45): ("6.40829", "9.54123"),
               (24, 49): ("6.44947", "9.60840"), (26, 53): ("6.48486", "9.66611"),
               (1, 2): ("2 / Real.log (4 / 3)", "3 / Real.log (4 / 3)")}.get((P, Q))
        if num:
            paper += f"""
/-- Numeric paper form: for infinitely many `n`, `σ_T(n) > {num[0]} log n` (`T`-steps) and
`σ(n) > {num[1]} log n` (standard steps). -/
theorem long_stopping_AL_{P}_{Q}_paper_num :
    {{n : ℕ | ∃ t, IsTotalStopT n t ∧ {num[0]} * Real.log n < t}}.Infinite ∧
      {{n : ℕ | ∃ t, IsTotalStop n t ∧ {num[1]} * Real.log n < t}}.Infinite :=
  al_paper_{P}_{Q} (units_of_covered c_1_1 c_1_2)
"""
            extra.append(f"long_stopping_AL_{P}_{Q}_paper_num")
        for x in extra:
            paper_audit += f"""
/--
info: 'Collatz.LSA.{x}' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Collatz.LSA.{x}
"""
    buf = io.StringIO()
    if top:
        buf.write("\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n")
        for x in top:
            emit_split(buf, x)
    top_src = buf.getvalue()
    with open(os.path.join(d, "Final.lean"), "w") as f:
        if modsys:  # the generated modules privately, the library publicly (as in `import_lines`)
            f.write(import_lines([x for x in fin + ["Collatz.LongStopALCor"] if not x.startswith(pre + ".")],
                            [x for x in fin if x.startswith(pre + ".")]) + "\npublic section\n")
        else:
            f.write("".join(f"import {x}\n" for x in fin + ["Collatz.LongStopALCor"]))
        f.write(f"""
namespace Collatz.LSA
{top_src}
/-- Infinitely many `n` need `σ(n) ≥ γ log n - c` steps with `γ = {Q}/({Q} log 2 - {P} log 3)`:
the kernel-run Applegate–Lagarias search with ratio `{P}/{Q}` covers all `3`-adic units. -/
theorem long_stopping_AL_{P}_{Q} (N : ℕ) : ∃ n L, N ≤ L ∧ 1 ≤ n ∧ kstepT^[L + 2] n = 1 ∧
    (∀ i < L + 2, kstepT^[i] n ≠ 1) ∧
    ({Q} : ℕ) * Real.log n - 2 * ({P} : ℕ) * Real.log 3 ≤
      (({Q} : ℕ) * Real.log 2 - ({P} : ℕ) * Real.log 3) * (L + 2 : ℕ) :=
  long_stopping_AL (units_of_covered c_1_1 c_1_2) N
{paper}
end Collatz.LSA
{tail[len("end Collatz.LSA"):]}/--
info: 'Collatz.LSA.long_stopping_AL_{P}_{Q}' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Collatz.LSA.long_stopping_AL_{P}_{Q}
{paper_audit}""")
    listing.append((f"{pre}.Final", 0, fin + ["Collatz.LongStopALCor"]))
    with open(os.path.join(d, "modules.txt"), "w") as f:
        for n, w, imps in listing:
            f.write(f"{n} {w} {' '.join(imps)}\n")
    print(f"leaves={len(L)} inner={len(S)} work={W(roots[0]) + W(roots[1])} "
          f"chunk_modules={len(kmods)} assembly_modules={len(amods)}", file=sys.stderr)


if __name__ == "__main__":
    main()

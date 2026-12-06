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
       gen_al.py --sort TREE SORTED.zst
       gen_al.py [--form ...] [--checker ...] [--group N] [--costs COSTS] --plan NSHARDS MODCOST SHARDDIR
                 SORTED P Q OUT TAG [BUDGET] [FANIN]
       gen_al.py [--form ...] [--checker ...] [--group N] [--cert CERT] --shard SHARDFILE P Q OUT TAG

The first two forms read the whole tree into memory (24/49: 13.5 million leaves, about 4.4 GB).
The last three are the streaming generation of .github/workflows/al.yml, with the same files byte
for byte and memory independent of the size of the tree (see "streaming generation" below):
--sort puts the tree into depth-first preorder (GNU sort), --plan writes the assembly, Final.lean,
modules.txt and the shard files (the tree lines of each shard's chunk modules), --shard the chunk
modules of one shard file.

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
import gzip
import io
import lzma
import shlex
import subprocess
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
# 27.3 us per unit. On coarser leaves the fit underestimates checker 5: 24/49 and 26/53 regions
# (kanon, each module run interleaved with its checker 4 twin) took 1.11-1.12 (tree W0 = 1e5) and
# 1.21-1.26 (W0 = 1e6, the setting for 1/2) times as long per cost5 unit as checker 4 per unit.
# BUDGET5 = 3.4e6 = 4e6 / 1.18 keeps a chunk module at about 1.8 min on a runner for such trees.
# (The coefficients are not refitted: the measurements give module totals only, not entries and
# chain nodes separately, and a uniform factor is the same as a budget change.)
ENT5, PROC5, NODE5, LEAF5 = 1.33, 0.0, 0.92, 0.0
BUDGET5 = 3_400_000  # checker 5: the default BUDGET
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


# ---- streaming generation (bounded memory; scripts/al_cert.c and the passes below) ----
# The tree file of al_vec / al_gpu lists the classes in no useful order (the tasks' lines
# interleave). `--sort` writes it in depth-first preorder (a class before its children, children in
# the order of their digit 0, 1, 2), normalized: `S r m` and `L r m 1 work T_1,...` with the bands
# trimmed as in read_tree (`# ...` lines dropped, after checking `# done ... fail=0`). The order is
# that of the key "base-3 digits of r, least significant first" (a prefix sorts before its
# extensions), sorted by GNU sort in bounded memory (AL_SORT_MEM, default 1G; temporary files,
# zstd-compressed, next to OUT). OUT is written with zstd.
DIG9 = ["".join(str(x // 3 ** i % 3) for i in range(9)) for x in range(3 ** 9)]


def open_text(path):
    """A text file, plain, .xz, .gz or .zst (the last through `zstd -dc`)."""
    if path.endswith(".xz"):
        return lzma.open(path, "rt")
    if path.endswith(".gz"):
        return gzip.open(path, "rt")
    if path.endswith(".zst"):
        return ZstdIn(path)
    return open(path)


class ZstdIn:
    def __init__(self, path):
        self.p = subprocess.Popen(["zstd", "-dcq", path], stdout=subprocess.PIPE)
        self.f = io.TextIOWrapper(self.p.stdout, encoding="utf-8")

    def __enter__(self):
        return self.f

    def __exit__(self, *exc):
        self.f.close()
        if self.p.wait() and not exc[0]:
            sys.exit(f"zstd -dc failed ({self.p.returncode})")


def sort_tree(tree, out):
    tmp = os.path.dirname(os.path.abspath(out))
    mem = os.environ.get("AL_SORT_MEM", "1G")
    q = shlex.quote
    p = subprocess.Popen(
        ["bash", "-o", "pipefail", "-c",
         f"LC_ALL=C sort -t '\t' -k1,1 -S {q(mem)} -T {q(tmp)} --compress-program=zstd | cut -f2- "
         f"| zstd -q -f -o {q(out)}"], stdin=subprocess.PIPE)
    w = io.TextIOWrapper(p.stdin, encoding="utf-8", write_through=False)
    done = False
    with open_text(tree) as f:
        for line in f:
            t = line.split()
            if not t:
                continue
            if t[0] == "S" or t[0] == "L":
                r, m = int(t[1]), int(t[2])
                if not (0 <= r < PW[m] and m >= 1):
                    sys.exit(f"class {r} {m}: not 0 <= r < 3^m")
                k, x = [], r
                for _ in range((m + 8) // 9):
                    x, d = divmod(x, 19683)
                    k.append(DIG9[d])
                key = "".join(k)[:m]
                if t[0] == "S":
                    w.write(f"{key}\tS {r} {m}\n")
                    continue
                if t[3] != "1":
                    sys.exit(f"leaf {r} {m} failed in the C mirror")
                ts = t[5].strip(",").split(",")
                while len(ts) > 1 and int(ts[-1]) == 0 and int(ts[-2]) == 0:
                    ts.pop()
                w.write(f"{key}\tL {r} {m} 1 {int(t[4])} {','.join(str(int(x)) for x in ts)}\n")
            elif line.startswith("# done"):
                if " fail=0 " not in line:
                    sys.exit("the tree run reported failures: " + line.strip())
                done = True
            elif not line.startswith("#"):
                sys.exit(f"bad tree line: {line.strip()}")
    w.close()
    if p.wait():
        sys.exit(f"sort failed ({p.returncode})")
    if not done:
        print("warning: the tree has no `# done` line", file=sys.stderr)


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


def children(v):  # 3^(m+1) + r + j 3^m = v + (2 + j) 3^m
    p = PW[level(v)]
    b = v + 2 * p
    return [b, b + p, b + 2 * p]


def name(v):
    r, m = rm(v)
    return f"c_{m}_{r}"


def digits(r, m):
    ds = []
    for _ in range(m):
        ds.append(r % 3)
        r //= 3
    return ds


def witness(x):
    """`x` as a Lean term: a numeral, or `V4.join` of 32768-bit digits when it is long."""
    if x < 1 << 32768:
        return hex(x)
    cs = []
    while x:
        cs.append(hex(x & ((1 << 32768) - 1)))
        x >>= 32768
    return "(V4.join [" + ", ".join(cs) + "])"


class Gen:
    """What the generated files of one check have in common (both generation paths use it)."""

    def __init__(self, P, Q, checker, form, group, out, tag, budget, fanin):
        self.P, self.Q, self.checker, self.group = P, Q, checker, group
        self.budget, self.fanin = budget, fanin
        self.modsys = form == "module"
        self.c3 = checker in (3, 4, 5)
        # the kernel checker: module of the definitions, its prefix in the statements, soundness
        self.kmod, self.kpre, self.smod = {1: ("Collatz.LSA.Basic", "", "Collatz.LongStopAL"),
                                           2: ("Collatz.LSA.V2", "V2.", "Collatz.LongStopAL2"),
                                           3: ("Collatz.LSA.V3", "V3.", "Collatz.LongStopAL3"),
                                           4: ("Collatz.LSA.V4", "V4.", "Collatz.LongStopAL4"),
                                           5: ("Collatz.LSA.V5", "V5.", "Collatz.LongStopAL5")}[checker]
        self.pre = f"ALGen.{tag}"
        self.d = os.path.join(out, "ALGen", tag)
        opts = ("set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
                "set_option Elab.async false\nset_option linter.all false\n\n")
        self.head = opts + ("public section\n\n" if self.modsys else "") + "namespace Collatz.LSA\n\n"
        self.tail = "end Collatz.LSA\n" + ("\nend\n" if self.modsys else "")
        self.P3 = [3 ** i for i in range(64)]

    def kname(self, i):
        return f"{self.pre}.K{i:05d}"

    def import_lines(self, lib, gen):
        """The import lines of a generated file: the library modules `lib` (public in a module,
        their declarations appear in the statements) and the generated modules `gen` (private in a
        module: only the proofs use them, so importers of this file do not load them)."""
        if not self.modsys:
            return "".join(f"import {x}\n" for x in lib + gen)
        return ("module\n\n" + "".join(f"public import {x}\n" for x in lib)
                + "".join(f"import {x}\n" for x in gen))

    def units(self, b, NL):
        """Checkers 4, 5: the roots of the chunk theorems of the block `b` (DFS order): its maximal
        subtrees with at most `group` leaves (NL: the leaf count, capped at group + 1)."""
        if self.checker not in (4, 5):
            return [b]
        out, stack = [], [b]
        while stack:
            v = stack.pop()
            if NL(v) <= self.group:
                out.append(v)
            else:
                stack.extend(reversed(children(v)))
        return out

    def block_number(self, b, isS, L, cert):
        """The subtree below the block root `b` -> `V4.blk`'s number: a leaf is the bit 0 and the
        fields of its bands (`pack_bands`) and certificate, a split the bit 1 and the fields of the
        numbers of its three children."""
        def rec(v, depth):
            if depth >= FUEL4:
                sys.exit(f"block {rm(b)}: deeper than the fuel {FUEL4}")
            x = Bits()
            if v in isS:
                x.put(1, 1)
                for c in children(v):
                    x.field(rec(c, depth + 1))
            else:
                x.put(0, 1)
                x.field(pack_bands(lbands(L[v])))
                x.field(cert[v])
            return x.v
        return rec(b, 0)

    def write_kmodule(self, mn, blocks, isS, L, cert, NL, kof=None):
        """The chunk module `mn` of the blocks `blocks` (isS: the splits, L: the leaves, cert: the
        certificates, NL: the capped leaf count of a class); kof: block or unit -> module name."""
        P, Q, checker = self.P, self.Q, self.checker
        kname = f"{self.pre}.{mn}"
        with open(os.path.join(self.d, mn + ".lean"), "w") as f:
            f.write(self.import_lines([self.kmod], []) + "\n" + self.head)
            for b in blocks:
                if checker == 4:  # one theorem per unit (subtree) of the block
                    for u in self.units(b, NL):
                        r, m = rm(u)
                        f.write(f"theorem k_{m}_{r} : V4.Ok {P} {Q} {r} {m} :=\n"
                                f"  V4.ok_intro {witness(self.block_number(u, isS, L, cert))} (by decide +kernel)\n")
                        if kof is not None:
                            kof[u] = kname
                    continue
                if checker == 5:  # one theorem per leaf
                    for u in self.units(b, NL):
                        r, m = rm(u)
                        f.write(f"theorem k_{m}_{r} : V5.Ok {P} {Q} {r} {m} :=\n"
                                f"  V5.ok_intro {witness(cert[u])} (by decide +kernel)\n")
                        if kof is not None:
                            kof[u] = kname
                    continue
                stack = [b]
                while stack:
                    v = stack.pop()
                    if v in isS:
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
                        f.write(f"theorem k_{m}_{r} : {self.kpre}chunk {P} {Q} {F} {ds[0]} [{js}] [{ts}] = true := by\n"
                                f"  decide +kernel\n")
                if kof is not None:
                    kof[b] = kname
            f.write(self.tail)

    def emit_split(self, f, v):
        r, m = rm(v)
        a, b, c = (name(x) for x in children(v))
        f.write(f"theorem {name(v)} : Covered {self.P} {self.Q} {r} {self.P3[m]} :=\n"
                f"  covered_split (P := {self.P}) (Q := {self.Q}) (r := {r}) (M := {self.P3[m]}) {a} {b} {c}\n\n")

    def emit_leaf(self, f, v):
        r, m = rm(v)
        ds = digits(r, m)
        f.write(f"theorem {name(v)} : Covered {self.P} {self.Q} {r} {self.P3[m]} :=\n"
                f"  {self.kpre}chunk{'N' if self.checker == 3 else ''}_sound' (Or.{'inl' if ds[0] == 1 else 'inr'} rfl) "
                f"rfl k_{m}_{r}\n\n")

    def emit_region4(self, f, v, nodes, aleaf, home):
        """Checker 4: the classes `nodes` (post-order) of the region of `v` as few declarations:
        a theorem for `v` and for the splits at depths divisible by NAME4 below it; the other
        classes are proved inline (each declaration costs about 470 bytes of .olean)."""
        P, Q, P3, kpre = self.P, self.Q, self.P3, self.kpre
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

    def write_amodule(self, mn, imports, v, nodes, aleaf, home):
        """The assembly module `mn`: the classes `nodes` (post-order) of the region of `v`."""
        with open(os.path.join(self.d, mn + ".lean"), "w") as f:
            f.write(self.import_lines([self.smod], imports) + "\n" + self.head)
            if self.checker in (4, 5):
                self.emit_region4(f, v, nodes, aleaf, home)
            else:
                for x in nodes:
                    (self.emit_leaf if x in aleaf else self.emit_split)(f, x)
            f.write(self.tail)

    def write_final(self, fin, top):
        """Final.lean (importing `fin`; checkers 3-5: the inner nodes `top` above the assembly
        modules, post-order, are proved in it); returns its modules.txt entry."""
        P, Q, pre, modsys, tail = self.P, self.Q, self.pre, self.modsys, self.tail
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
                self.emit_split(buf, x)
        top_src = buf.getvalue()
        with open(os.path.join(self.d, "Final.lean"), "w") as f:
            if modsys:  # the generated modules privately, the library publicly (as in `import_lines`)
                f.write(self.import_lines([x for x in fin + ["Collatz.LongStopALCor"] if not x.startswith(pre + ".")],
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
        return (f"{pre}.Final", 0, fin + ["Collatz.LongStopALCor"])

    def write_listing(self, listing):
        with open(os.path.join(self.d, "modules.txt"), "w") as f:
            for n, w, imps in listing:
                f.write(f"{n} {w} {' '.join(imps)}\n")


def parse_args(argv):
    o = dict(checker=2, cert=None, partial=False, costs=None, only=None, leaves=None, group=GROUP4,
             form="module", sort=False, plan=None, shard=False)
    while argv[:1] and argv[0].startswith("--"):
        a = argv[0]
        if a in ("--partial", "--sort", "--shard"):
            o[a[2:]] = True
            argv = argv[1:]
        elif a == "--plan":  # NSHARDS MODCOST SHARDDIR
            o["plan"] = (int(argv[1]), int(argv[2]), argv[3])
            argv = argv[4:]
        elif a in ("--checker", "--group"):
            o[a[2:]] = int(argv[1])
            argv = argv[2:]
        elif a in ("--cert", "--costs", "--only", "--leaves", "--form"):
            o[a[2:]] = argv[1]
            argv = argv[2:]
        else:
            sys.exit(f"unknown option {a}")
    return o, argv


def main():
    o, argv = parse_args(sys.argv[1:])
    if o["sort"]:
        if len(argv) != 2:
            sys.exit("usage: gen_al.py --sort TREE OUT.zst")
        sort_tree(argv[0], argv[1])
        return
    checker, certf, partial, costf, onlyf, leavesf = (o["checker"], o["cert"], o["partial"], o["costs"],
                                                      o["only"], o["leaves"])
    group, form, plan, shard = o["group"], o["form"], o["plan"], o["shard"]
    if checker not in (1, 2, 3, 4, 5):
        sys.exit("--checker must be 1, 2, 3, 4 or 5")
    if form not in ("module", "classic"):
        sys.exit("--form must be module or classic")
    # certificate checkers (4: checker 3 with compact statements; 5: its own certificates, packed
    # and assembled as checker 4 with one leaf per unit)
    c3 = checker in (3, 4, 5)
    if not c3 and (certf or costf or onlyf or leavesf or partial):
        sys.exit("--cert, --costs, --only, --leaves and --partial are only used with --checker 3, 4, 5")
    if group != GROUP4 and checker != 4:
        sys.exit("--group is only used with --checker 4")
    if checker == 5:  # one leaf per chunk theorem
        group = 1
    if checker == 4 and F != 64:
        sys.exit("checker 4: V4.Ok fixes the chain fuel 64")
    if plan or shard:
        if plan and shard or onlyf or leavesf or partial or (plan and certf) or (shard and costf):
            sys.exit("--plan takes --costs (checkers 3-5), --shard takes --cert (checkers 3-5); "
                     "no --only, --leaves, --partial")
        if c3 and plan and not costf or c3 and shard and not certf:
            sys.exit(f"--checker {checker} needs --costs with --plan and --cert with --shard")
    elif c3 and not (certf or costf):
        sys.exit(f"--checker {checker} needs --costs or --cert")
    if (onlyf and leavesf) or ((onlyf or partial) and not certf) or (leavesf and partial):
        sys.exit("--only needs --cert; --leaves excludes --only and --partial")
    tree, P, Q, out, tag = argv[0], int(argv[1]), int(argv[2]), argv[3], argv[4]
    budget = int(argv[5]) if len(argv) > 5 else (BUDGET5 if checker == 5 else 2_000_000)
    fanin = int(argv[6]) if len(argv) > 6 else 1000
    g = Gen(P, Q, checker, form, group, out, tag, budget, fanin)
    os.makedirs(g.d, exist_ok=True)
    if plan:
        return plan_stream(g, tree, costf, *plan)
    if shard:
        return shard_kmodules(g, tree, certf)
    whole_tree(g, tree, certf, costf, onlyf, leavesf, partial)


def whole_tree(g, tree, certf, costf, onlyf, leavesf, partial):
    """The generation from the whole tree in memory (any order of the tree file)."""
    checker, c3, group, budget, fanin, pre, d = g.checker, g.c3, g.group, g.budget, g.fanin, g.pre, g.d
    S, L = read_tree(tree)
    cert = (read_cert5 if checker == 5 else read_cert)(certf) if certf and not leavesf else None
    if c3:
        read_costs(costf or certf, L, checker)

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
    listing = []

    def leaves_below(b):
        stack, out = [b], []
        while stack:
            v = stack.pop()
            if v in S:
                stack.extend(children(v))
            else:
                out.append(v)
        return out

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
                for u in g.units(b, NL):
                    kof[u] = kname
            listing.append((kname, sum(W(b) for b in mod), [g.kmod]))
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
        g.write_kmodule(mn, mod, S, L, cert, NL, kof)
        listing.append((f"{pre}.{mn}", sum(W(b) for b in mod), [g.kmod]))
    if want is not None:
        print(f"{len(listing)} chunk modules written", file=sys.stderr)
        return
    if skipped:
        g.write_listing(listing)
        print(f"partial: {len(listing)} chunk modules written, {skipped} without certificates, "
              f"no assembly", file=sys.stderr)
        return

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
        g.write_amodule(mn, imports, v, nodes, aleaf, home)
        hname = f"{pre}.{mn}"  # one string per module, not per class
        for x in nodes:
            home[x] = hname
        amods.append((f"{pre}.{mn}", len(nodes), [g.smod] + imports))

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
                     | {home[v] for v in roots if v in home}) + [g.smod]
    else:
        fin = sorted({home[v] for v in roots})
    listing.append(g.write_final(fin, top))
    g.write_listing(listing)
    print(f"leaves={len(L)} inner={len(S)} work={W(roots[0]) + W(roots[1])} "
          f"chunk_modules={len(kmods)} assembly_modules={len(amods)}", file=sys.stderr)


# ---- the streaming generation: --plan (generate job) and --shard (chunk jobs) ----
# --plan NSHARDS MODCOST SHARDDIR reads the tree in preorder (`--sort`) and, for checkers 3-5, the
# costs of its leaves in the same order (`al_cert P Q H cost|x7cost` on that file), in three passes:
#   1. the work of every class; the inner classes (work > BUDGET) are kept (a set; few: about one
#      per chunk module);
#   2. the blocks (a class not inner whose parent is inner) and their packing into chunk modules,
#      exactly as above (a block is a contiguous run of lines, held in memory until it ends); the
#      classes above the bottom of the assembly that are in no assembly module (`top`: they fail
#      the fan-in or NODES3 bound) are kept;
#   3. the same blocks again: the assembly modules (each one a subtree region, held until it ends),
#      Final.lean and modules.txt, and per shard the lines of its chunk modules (the same
#      contiguous assignment as scripts/al_shard.py with AL_MODCOST = MODCOST) in
#      SHARDDIR/sh-<shard>.txt.gz: `K <i>` before the lines of the chunk module i.
# The files are those of the whole-tree generation, byte for byte (the K modules are written by
# --shard). Memory: the two sets, a few numbers per chunk and assembly module, one block and one
# assembly region; not the tree.
# --shard: TREE is one SHARDDIR/sh-<shard>.txt.gz; writes its chunk modules (checkers 3-5: with
# the certificates CERT, `al_cert P Q H [x7]` on that file, in the same order).

def tree_items(path, costs, g):
    """(class, weight or None for a split, line) of the preorder tree file `path`, checked to be a
    complete ternary prefix tree over 1, 2 mod 3; the weight of a leaf is W of the whole-tree path
    (checkers 3-5: its cost, from the C lines of `costs` in the same order)."""
    c3, checker = g.c3, g.checker
    exp = [code(2, 1), code(1, 1)]  # the classes still expected, the next one last
    with open_text(path) as f, (open_text(costs) if c3 else io.StringIO()) as cf:
        cit = (x for x in cf if x.startswith("C "))
        for line in f:
            t = line.split()
            r, m = int(t[1]), int(t[2])
            if r >= PW[m]:
                sys.exit(f"class {r} {m}: not 0 <= r < 3^m")
            v = PW[m] + r
            if not exp or exp[-1] != v:
                sys.exit(f"the tree file is not a complete prefix tree in preorder (gen_al.py --sort): "
                         f"class {r} {m} where {rm(exp[-1]) if exp else 'the end'} was expected")
            exp.pop()
            if t[0] == "S":
                p = PW[m]
                b = v + 2 * p
                exp.extend((b + 2 * p, b + p, b))
                yield v, None, line
                continue
            if t[0] != "L" or t[3] != "1":
                sys.exit(f"bad tree line: {line.strip()}")
            work = int(t[4])
            if c3:
                c = next(cit, None)
                if c is None:
                    sys.exit(f"leaf {r} {m} has no cost")
                ct = c.split("|", 1)[0].split()
                if int(ct[1]) != r or int(ct[2]) != m:
                    sys.exit(f"the costs are not in the order of the tree: {ct[1]} {ct[2]} for the leaf {r} {m}")
                if int(ct[3]) != work:
                    sys.exit(f"leaf {(r, m)}: v2steps {int(ct[3])} of the costs differs from its work {work}")
                w = cost5(ct) if checker == 5 else int(ct[4]) + SCAN3 * int(ct[5]) + LEAF3
            else:
                w = work + 1
            yield v, w, line
        if exp:
            sys.exit(f"the tree file ends before the class {rm(exp[-1])}")
        if next(cit, None) is not None:
            sys.exit("more costs than leaves")


def block_tree(g, buf):
    """The block `buf` ((class, weight, line) in preorder) as indices into `buf`: the children of
    every split (None for a leaf), `stop` (the bottom of the assembly tree: a unit for checkers 4,
    5, a leaf otherwise) and the classes of the assembly tree in the block in post-order (down to
    the stop classes)."""
    n = len(buf)
    kids = [None] * n
    stack = []
    for i in range(n):
        if stack:
            fr = stack[-1]
            kids[fr[0]].append(i)
            fr[1] -= 1
            if not fr[1]:
                stack.pop()
        if buf[i][1] is None:
            kids[i] = []
            stack.append([i, 3])
    stop = [k is None for k in kids]
    if g.checker in (4, 5):
        nl = [1] * n
        cap = g.group + 1
        for i in range(n - 1, -1, -1):
            k = kids[i]
            if k is not None:
                nl[i] = min(cap, nl[k[0]] + nl[k[1]] + nl[k[2]])
        st = [0]
        while st:
            i = st.pop()
            if nl[i] <= g.group:
                stop[i] = True
            else:
                st.extend(kids[i])
    ev = []
    st = [(0, False)]
    while st:
        i, exp = st.pop()
        if stop[i]:
            ev.append(i)
        elif exp:
            ev.append(i)
        else:
            st.append((i, True))
            st.extend((c, False) for c in reversed(kids[i]))
    return kids, stop, ev


def stream_blocks(g, tree, costs, inner, on_block, on_inner):
    """Pass over the tree: on_block(buf, k) for every block (in DFS order) with its chunk module
    index k (the packing of the whole-tree path), on_inner(v) when an inner class ends (post-order).
    Returns the work of every chunk module and the numbers of leaves and splits."""
    budget = g.budget
    kw, k, cw, ncur = [], 0, 0, 0
    frames = []  # inner classes above the current line: [class, children still to come]
    buf, rem = None, 0
    nleaf = nsplit = 0
    for v, w, line in tree_items(tree, costs, g):
        if w is None:
            nsplit += 1
        else:
            nleaf += 1
        if buf is None:
            if w is None and v in inner:
                frames.append([v, 3])
                continue
            buf, rem = [], 1
        buf.append((v, w, line))
        rem += 2 if w is None else -1
        if rem:
            continue
        bw = sum(x[1] for x in buf if x[1] is not None)
        if ncur and cw + bw > budget:
            kw.append(cw)
            k, cw, ncur = k + 1, 0, 0
        ncur += 1
        cw += bw
        on_block(buf, k)
        buf = None
        while frames:
            fr = frames[-1]
            fr[1] -= 1
            if fr[1]:
                break
            frames.pop()
            on_inner(fr[0])
    if ncur:
        kw.append(cw)
    return kw, nleaf, nsplit


def plan_stream(g, tree, costs, nshards, modcost, sdir):
    c3, checker, budget, fanin = g.c3, g.checker, g.budget, g.fanin
    roots = [code(1, 1), code(2, 1)]
    # pass 1: the inner classes (work > budget)
    inner = set()
    frames = []
    total = 0
    for v, w, _ in tree_items(tree, costs, g):
        if w is None:
            frames.append([v, 0, 3])
            continue
        total += w
        while frames:
            fr = frames[-1]
            fr[1] += w
            fr[2] -= 1
            if fr[2]:
                break
            frames.pop()
            w = fr[1]
            if w > budget:
                inner.add(fr[0])

    # pass 2: the classes above the bottom assembly regions (not pred: the fan-in, or for checkers
    # 3-5 the class count NODES3, is exceeded; a unit or block is always a region)
    top = set()
    agg = []  # per open inner class: [kmin, kmax, size]

    def p2_block(buf, k):
        kids, stop, ev = block_tree(g, buf)
        if checker in (4, 5):
            sz = {}
            for i in ev:
                if stop[i]:
                    sz[i] = 1
                else:
                    s = 1 + sz[kids[i][0]] + sz[kids[i][1]] + sz[kids[i][2]]
                    sz[i] = s
                    if s > NODES3:
                        top.add(buf[i][0])
            s = sz[0]
        else:
            s = len(buf)
        p2_up(k, k, s)

    def p2_up(kmin, kmax, s):
        if agg:
            a = agg[-1]
            a[0] = min(a[0], kmin)
            a[1] = max(a[1], kmax)
            a[2] += s

    def p2_inner(v):
        kmin, kmax, s = agg.pop()
        s += 1
        if kmax - kmin + 1 > fanin or (c3 and s > NODES3):
            top.add(v)
        p2_up(kmin, kmax, s)

    # the aggregates of an inner class start when it is entered: stream_blocks pushes its frame;
    # mirror that here by wrapping the inner set lookups
    class Inner:
        def __contains__(self, v):
            if v in inner:
                agg.append([1 << 62, -1, 0])
                return True
            return False

    kw, nleaf, nsplit = stream_blocks(g, tree, costs, Inner(), p2_block, p2_inner)
    if agg:
        sys.exit("internal error: open inner classes")
    nk = len(kw)

    # the shard of every chunk module: scripts/al_shard.py's assignment (contiguous ranges of the
    # modules in order, module i of weight w_i = kw[i] + modcost, the weight c_i before it and the
    # total W, to shard floor((2 c_i + w_i) nshards / (2 W)))
    shard_of = [0] * nk
    tot = sum(kw) + nk * modcost
    c = 0
    for i in range(nk):
        w = kw[i] + modcost
        shard_of[i] = (2 * c + w) * nshards // (2 * tot)
        c += w

    # pass 3: the assembly modules and the shard files
    os.makedirs(sdir, exist_ok=True)
    shf = [gzip.open(os.path.join(sdir, f"sh-{s}.txt.gz"), "wt", compresslevel=6) for s in range(nshards)]
    amods, home, region, topl = [], {}, [], []
    lastk = [-1]

    def node(x, al, k):
        if x in top:
            if region:
                sys.exit("internal error: a region below a top class is not closed")
            if c3:
                topl.append(x)
                return
            # checkers 1, 2: one module per class above the regions, importing its children's
            mn = f"A{len(amods):05d}"
            imports = sorted(home[c] for c in children(x))
            g.write_amodule(mn, imports, x, [x], (), home)
            home[x] = f"{g.pre}.{mn}"
            amods.append((f"{g.pre}.{mn}", 1, [g.smod] + imports))
            return
        region.append((x, al, k))
        r, m = rm(x)
        if m > 1 and PW[m - 1] + r % PW[m - 1] not in top:
            return
        # x is the root of a region: its assembly module
        mn = f"A{len(amods):05d}"
        imports = sorted({g.kname(e[2]) for e in region if e[2] is not None})
        nodes = [e[0] for e in region]
        g.write_amodule(mn, imports, x, nodes, {e[0] for e in region if e[1]}, ())
        home[x] = f"{g.pre}.{mn}"
        amods.append((f"{g.pre}.{mn}", len(nodes), [g.smod] + imports))
        region.clear()

    def p3_block(buf, k):
        f = shf[shard_of[k]]
        if k != lastk[0]:
            f.write(f"K {k}\n")
            lastk[0] = k
        f.writelines(x[2] for x in buf)
        kids, stop, ev = block_tree(g, buf)
        for i in ev:
            node(buf[i][0], stop[i], k)

    def p3_inner(v):
        node(v, False, None)

    kw3, _, _ = stream_blocks(g, tree, costs, inner, p3_block, p3_inner)
    for f in shf:
        f.close()
    if kw3 != kw or region:
        sys.exit("internal error: the passes disagree")
    listing = [(g.kname(i), kw[i], [g.kmod]) for i in range(nk)] + amods
    if c3:
        fin = sorted({home[c] for x in topl for c in children(x) if c in home}
                     | {home[v] for v in roots if v in home}) + [g.smod]
    else:
        fin = sorted({home[v] for v in roots})
    listing.append(g.write_final(fin, topl))
    g.write_listing(listing)
    print(f"leaves={nleaf} inner={nsplit} work={total} "
          f"chunk_modules={nk} assembly_modules={len(amods)} shards={nshards}", file=sys.stderr)


def shard_kmodules(g, path, certf):
    """The chunk modules of one shard file (--plan), with the certificates of its leaves."""
    checker, c3 = g.checker, g.c3
    nmod = 0
    with open_text(path) as f, (open_text(certf) if c3 else io.StringIO()) as cf:
        cit = (x for x in cf if x.startswith("C "))
        mod = None

        def flush():
            nonlocal nmod
            if mod is None:
                return
            k, lines = mod
            isS, L, cert, blocks = set(), {}, {}, []
            exp = []
            for line in lines:
                t = line.split()
                r, m = int(t[1]), int(t[2])
                if r >= PW[m]:
                    sys.exit(f"class {r} {m}: not 0 <= r < 3^m")
                v = PW[m] + r
                if not exp:
                    blocks.append(v)
                elif exp.pop() != v:
                    sys.exit(f"chunk module {k}: the class {r} {m} is out of place")
                if t[0] == "S":
                    isS.add(v)
                    p = PW[m]
                    b = v + 2 * p
                    exp.extend((b + 2 * p, b + p, b))
                    continue
                if t[0] != "L" or t[3] != "1":
                    sys.exit(f"bad shard line: {line.strip()}")
                ts = [int(x) for x in t[5].strip(",").split(",")]
                while len(ts) > 1 and ts[-1] == 0 and ts[-2] == 0:
                    ts.pop()
                L[v] = leafval(int(t[4]), -1, ts)
                if c3:
                    c = next(cit, None)
                    if c is None:
                        sys.exit(f"leaf {r} {m} has no certificate")
                    if checker == 5:
                        head, n = c.split("|")
                    else:
                        head, pm, tr = c.split("|")
                    h = head.split()
                    if int(h[1]) != r or int(h[2]) != m:
                        sys.exit(f"the certificates are not in the order of the shard: {h[1]} {h[2]} "
                                 f"for the leaf {r} {m}")
                    if int(h[3]) != int(t[4]):
                        sys.exit(f"leaf {(r, m)}: v2steps {int(h[3])} of the certificate differs from "
                                 f"its work {int(t[4])}")
                    cert[v] = int(n, 16) if checker == 5 else cert_number(pm.split(), tr.split())
            if exp:
                sys.exit(f"chunk module {k}: a block is incomplete")
            nleaf = {}
            if checker in (4, 5):
                for v in sorted(isS, reverse=True):  # children (larger codes) before parents
                    nleaf[v] = min(g.group + 1, sum(nleaf.get(c, 1) for c in children(v)))
            g.write_kmodule(f"K{k:05d}", blocks, isS, L, cert, lambda v: nleaf.get(v, 1))
            nmod += 1

        for line in f:
            if line.startswith("K "):
                flush()
                mod = (int(line.split()[1]), [])
            elif mod is None:
                sys.exit("a shard file starts with `K <module>`")
            else:
                mod[1].append(line)
        flush()
        if c3 and next(cit, None) is not None:
            sys.exit("more certificates than leaves")
    print(f"{nmod} chunk modules written", file=sys.stderr)


if __name__ == "__main__":
    main()

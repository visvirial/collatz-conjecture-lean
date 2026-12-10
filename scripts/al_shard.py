#!/usr/bin/env python3
"""al_shard.py: the job assignments of an AL check (scripts/gen_al.py's modules.txt) and the chunk
oleans an assembly job reads.

  al_shard.py K MODULES SHARD NSH          the K (chunk) modules of chunk shard SHARD of NSH
  al_shard.py KMAP MODULES NSH             `<K module> <shard>` for every K module
  al_shard.py KPART MODULES SHARD NSH PART NPART
                                           part PART (0..NPART-1) of the K modules of chunk shard
                                           SHARD of NSH: the shard's range cut again into NPART
                                           contiguous ranges of about equal weight (al.yml checks
                                           a shard in parts and caches the oleans after each)
  al_shard.py A1 MODULES SHARD NSH         the modules.txt lines of the bottom assembly modules
                                           (importing no other assembly module) of assemble1 job
                                           SHARD of NSH
  al_shard.py NEED MODULES OLEANDIR A1 SHARD NSH | A
                                           the K modules that assemble1 job SHARD (resp. the final
                                           assembly job, given the oleans already in OLEANDIR;
                                           AL_A_EXPORTED_OK=1 as in al_build.sh)
                                           reads: in module form the K imports of the modules it
                                           compiles (a module-form compile loads the exported part
                                           of its direct imports only, scripts/al_build.sh), in
                                           classic form every K module they import transitively

Both assignments are contiguous: the modules in modules.txt order (the depth-first order of the
tree, as gen_al.py writes them) are cut into NSH ranges of about equal weight, module i going to
shard floor((2 c_i + w_i) NSH / (2 W)), where w_i is its weight, c_i the weight before it and W the
total (exact integer arithmetic). K weights: the estimate of modules.txt plus AL_MODCOST (default
1000000; al.yml uses AL3_MODCOST for checkers 3-5), the same rule as gen_al.py --plan; A1 weights:
the class count plus AL_AMODCOST (default 4000). An assembly module covers a subtree, so its chunk
modules are close together in this order: an assemble1 job reads the K oleans of few chunk shards
(about NSH_K / NSH_A + 1), which keeps the artifact downloads of the assembly small.
"""
import os
import re
import sys

KRE = re.compile(r"^ALGen\..*\.K[0-9]+$")
ARE = re.compile(r"^ALGen\..*\.(A[0-9]+|Final)$")


def read(path):
    with open(path) as f:
        return [l.split() for l in f if l.strip()]


def ranges(items, weight, nsh):
    """shard of every item (contiguous ranges of about equal total weight)"""
    w = [weight(x) for x in items]
    tot = sum(w)
    out, c = [], 0
    for x in w:
        out.append((2 * c + x) * nsh // (2 * tot) if tot else 0)
        c += x
    return out


def kmods(lines):
    return [l for l in lines if KRE.match(l[0])]


def kshards(lines, nsh):
    mc = int(os.environ.get("AL_MODCOST", "1000000"))
    ks = kmods(lines)
    return ks, ranges(ks, lambda l: int(l[1]) + mc, nsh)


def bottom(lines):
    return [l for l in lines if not KRE.match(l[0]) and not any(ARE.match(i) for i in l[2:])]


def a1(lines, shard, nsh):
    mc = int(os.environ.get("AL_AMODCOST", "4000"))
    bs = bottom(lines)
    return [l for l, s in zip(bs, ranges(bs, lambda l: int(l[1]) + mc, nsh)) if s == shard]


def need(lines, modfile, out, args):
    gendir = os.path.dirname(modfile)
    module = open(os.path.join(gendir, "Final.lean")).readline().rstrip("\n") == "module"
    obj = lambda m: os.path.join(out, *m.split(".")) + ".olean"

    def done(m):  # as scripts/al_build.sh A (AL_A_EXPORTED_OK=1: the .olean alone)
        o = obj(m)[: -len(".olean")]
        full = module and os.environ.get("AL_A_EXPORTED_OK") != "1"
        parts = (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig") if full else (".olean",)
        return all(os.path.isfile(o + e) and os.path.getsize(o + e) > 0 for e in parts)

    if args[0] == "A1":
        todo = [l[0] for l in a1(lines, int(args[1]), int(args[2]))]
    elif args[0] == "A":
        todo = [l[0] for l in lines if not KRE.match(l[0]) and not done(l[0])]
    else:
        sys.exit("NEED: A1 SHARD NSH or A")
    imps = {l[0]: [i for i in l[2:] if i.startswith("ALGen.")] for l in lines}
    seen, res, stack = set(todo), set(), list(todo)
    while stack:
        m = stack.pop()
        for i in imps.get(m, ()):
            if KRE.match(i):
                res.add(i)
            elif not module and i not in seen:  # classic form: transitively
                seen.add(i)
                stack.append(i)
    # in modules.txt order
    return [l[0] for l in lines if l[0] in res]


def main(a):
    if len(a) < 2:
        sys.exit(__doc__)
    lines = read(a[1])
    if a[0] == "K":
        ks, sh = kshards(lines, int(a[3]))
        print("".join(f"{l[0]}\n" for l, s in zip(ks, sh) if s == int(a[2])), end="")
    elif a[0] == "KPART":
        ks, sh = kshards(lines, int(a[3]))
        mine = [l for l, s in zip(ks, sh) if s == int(a[2])]
        mc = int(os.environ.get("AL_MODCOST", "1000000"))
        pa = ranges(mine, lambda l: int(l[1]) + mc, int(a[5]))
        print("".join(f"{l[0]}\n" for l, p in zip(mine, pa) if p == int(a[4])), end="")
    elif a[0] == "KMAP":
        ks, sh = kshards(lines, int(a[2]))
        print("".join(f"{l[0]} {s}\n" for l, s in zip(ks, sh)), end="")
    elif a[0] == "A1":
        print("".join(" ".join(l) + "\n" for l in a1(lines, int(a[2]), int(a[3]))), end="")
    elif a[0] == "NEED":
        print("".join(m + "\n" for m in need(lines, a[1], a[2], a[3:])), end="")
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])

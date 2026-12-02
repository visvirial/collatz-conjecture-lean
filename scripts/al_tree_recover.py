# al_tree_recover.py TREE SPLIT MMAX OUT SKIPLIST (after an interrupted al_gpu/al_s1ref tree run): keep the records above level SPLIT and those of the
# level-SPLIT roots whose leaves cover the root completely; list those roots for SKIP=
import sys
src, split, mmax, out, skl = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], sys.argv[5]
M = 3 ** split
cov = {}
n = 0
with open(src) as f:
    for l in f:
        if not l.endswith("\n"): break
        if l[0] == "L":
            p = l.split(" ", 3); r, m = int(p[1]), int(p[2])
            if m >= split: k = r % M; cov[k] = cov.get(k, 0) + 3 ** (mmax - m)
full = 3 ** (mmax - split)
done = {k for k, w in cov.items() if w == full}
bad = {k for k, w in cov.items() if w > full}
print("roots with leaves", len(cov), "complete", len(done), "partial", len(cov) - len(done), "over", len(bad))
assert not bad
kept = drop = 0
with open(src) as f, open(out, "w") as g:
    for l in f:
        if not l.endswith("\n"): break
        if l[0] in "SLH":
            p = l.split(" ", 3); r, m = int(p[1]), int(p[2])
            if m >= split and r % M not in done: drop += 1; continue
            kept += 1; g.write(l)
        elif l.startswith("# TREE"): g.write(l)
print("kept", kept, "dropped", drop)
open(skl, "w").write("".join(f"{k}\n" for k in sorted(done)))

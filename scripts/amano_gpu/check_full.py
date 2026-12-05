#!/usr/bin/env python3
"""check_full.py DIR [DIR ...] : check the outputs of a full amano_gpu run (run_blocks.sh, block size
4096) and compare the totals with Table 2 of Amano's preprint (levels 15..37).

Each DIR holds block outputs B.txt (B = block number). A block may appear in several DIRs; the copies
must be identical. Checks: every block 0..625 is present; its 'C From' header and F lines cover
exactly the roots B*4096+1 .. min((B+1)*4096, 2563281) in order (F lines carry the 1-based root
index); every F count equals the sum of its per-level list; the block's 'C [..] sum' line equals the
sum of its F lines; no 'Error'/'Exceeds' lines. Prints the per-level totals, the differences from
Table 2, and the maximal level. Exit 0 iff all checks pass and the totals equal Table 2.
With --partial, missing blocks are reported but not an error and Table 2 is not compared."""
import os, re, sys, hashlib

N, BS = 2563281, 4096
NB = (N + BS - 1) // BS
# Amano, Table 2: number of critical paths with l = 15..37 (levels 1..14 are the certificate up to 14)
TABLE2 = [453340, 1260293, 3401901, 8925553, 22496469, 54348400, 124688261, 269621335, 542983077,
          1006813061, 1688508366, 2502130300, 3196943303, 3416750430, 2942079419, 1948191245,
          943786096, 315669869, 67543670, 8465899, 563978, 16852, 186]
TABLE2_ALL = 19065883794          # total including levels 1..14
LOW = [4, 0, 2, 4, 10, 28, 82, 242, 714, 2119, 6298, 18660, 54992, 159336]   # levels 1..14

def main():
    args = sys.argv[1:]
    partial = "--partial" in args
    dirs = [a for a in args if a != "--partial"]
    files = {}
    errors = []
    for d in dirs:
        for f in os.listdir(d):
            m = re.fullmatch(r"(\d+)\.txt", f)
            if not m: continue
            b = int(m.group(1)); p = os.path.join(d, f)
            h = hashlib.sha256(open(p, "rb").read()).hexdigest()
            if b in files and files[b][1] != h: errors.append(f"block {b}: copies differ ({files[b][0]} vs {p})")
            files.setdefault(b, (p, h))
    missing = [b for b in range(NB) if b not in files]
    extra = [b for b in files if b >= NB]
    if extra: errors.append(f"unexpected blocks {extra[:10]}")
    tot = [0] * 25; nF = 0; maxL = 0; maxL_root = None
    for b in sorted(files):
        if b >= NB: continue
        p = files[b][0]
        lo, hi = b * BS + 1, min((b + 1) * BS, N)
        exp = lo; btot = [0] * 25; csum = None; hdr = False
        for line in open(p):
            if line.startswith("F "):
                m = re.fullmatch(r"F (\d+) L(\d+) \[([\d ]+) \] (\d+)\n", line)
                if not m: errors.append(f"block {b}: bad F line {line.strip()}"); continue
                cnt, L, lst, idx = int(m.group(1)), int(m.group(2)), list(map(int, m.group(3).split())), int(m.group(4))
                if idx != exp: errors.append(f"block {b}: root {idx}, expected {exp}"); exp = idx
                exp += 1
                if len(lst) != 25 or sum(lst) != cnt: errors.append(f"block {b}: root {idx}: count {cnt} != sum of list")
                for i, v in enumerate(lst): btot[i] += v
                if L > maxL: maxL, maxL_root = L, idx
                nF += 1
            elif line.startswith("C From"):
                hdr = True
                m = re.match(r"C From (\d+) to (\d+) ", line)
                if not m or (int(m.group(1)), int(m.group(2))) != (lo, hi): errors.append(f"block {b}: header {line.strip()}")
            elif line.startswith("C ["):
                m = re.fullmatch(r"C \[([\d ]+) \] (\d+)\n", line)
                csum = (list(map(int, m.group(1).split())), int(m.group(2))) if m else None
            elif line.startswith("C Elapsed"):
                pass
            else:
                errors.append(f"block {b}: unexpected line {line.strip()[:80]}")
        if not hdr: errors.append(f"block {b}: no header")
        if exp != hi + 1: errors.append(f"block {b}: roots end at {exp - 1}, expected {hi}")
        if csum is None or csum[0] != btot or csum[1] != sum(btot): errors.append(f"block {b}: C-sum line does not match its F lines")
        for i in range(25): tot[i] += btot[i]
    print(f"blocks {len(files)}/{NB}  missing {len(missing)}  F lines {nF}  max level {maxL} (root {maxL_root})")
    if missing: print("missing blocks:", " ".join(map(str, missing[:40])), "..." if len(missing) > 40 else "")
    print("level  ours  table2  diff")
    for i in range(25):
        t2 = TABLE2[i] if i < len(TABLE2) else 0
        if tot[i] or t2: print(f"{15 + i:5d} {tot[i]:14d} {t2:14d} {tot[i] - t2:+d}")
    s = sum(tot)
    print(f"total levels 15..39: {s}   table2 15..37: {sum(TABLE2)}   with levels 1..14: {s + sum(LOW)} (paper {TABLE2_ALL})")
    for e in errors[:50]: print("ERROR", e)
    if len(errors) > 50: print(f"... {len(errors)} errors")
    ok = not errors and (partial or (not missing and nF == N and tot[:len(TABLE2)] == TABLE2 and not any(tot[len(TABLE2):])))
    print("RESULT", "OK" if ok else "FAIL", "(partial)" if partial else "")
    sys.exit(0 if ok else 1)

main()

#!/bin/bash
# al_asm_check.sh: before an assembly job of .github/workflows/al.yml (env P Q TAG SHARDS CHECKER,
# RUNS = ids of earlier runs, GH_TOKEN, GITHUB_REPOSITORY): fetch the shard oleans of the earlier
# runs, refuse unless every shard carries a checker marker equal to this checkout's checker
# (Lean does not re-check imported theorems), and check the free disk space for the A oleans.
set -euo pipefail
mkdir -p "out/ALGen/$TAG"
if [ -n "${RUNS:-}" ]; then
  # out/dl: on the same disk as out/ALGen (out may be a link to /mnt)
  for id in $RUNS; do
    # artifact downloads fail now and then (HTTP 502, or 503 when the account's egress is over its
    # limit): retry the whole run with a growing pause
    for t in 1 2 3 4 5 6; do
      rm -rf "out/dl/$id"
      gh run download "$id" -R "$GITHUB_REPOSITORY" -p 'al-*' -D "out/dl/$id" && break
      [ "$t" = 6 ] && { echo "download of run $id failed 6 times"; exit 1; }
      echo "download of run $id failed (try $t), retrying"; sleep $((t * 120))
    done
  done
  find out/dl \( -name '*.olean' -o -name 'checker-*.txt' \) -exec mv -n -t "out/ALGen/$TAG" {} +
  rm -rf out/dl
  ls "out/ALGen/$TAG" | wc -l
fi
if [ "$CHECKER" = 4 ]; then CK="Collatz/LSA/V2.lean Collatz/LSA/V3.lean Collatz/LSA/V4.lean"; V=v4
elif [ "$CHECKER" = 3 ]; then CK="Collatz/LSA/V2.lean Collatz/LSA/V3.lean"; V=v3
elif [ "$CHECKER" = 1 ]; then CK=Collatz/LSA/Basic.lean; V=v1
else CK=Collatz/LSA/V2.lean; V=v2; fi
ck="$V $(cat lean-toolchain $CK | sha256sum | cut -c1-64)"
echo "checker of this run: $ck"
for s in $(seq 0 $((SHARDS - 1))); do
  f="out/ALGen/$TAG/checker-$s.txt"
  test -s "$f" || { echo "shard $s: no $f (shard missing, or checked before markers)"; exit 1; }
  [ "$(cat "$f")" = "$ck" ] || { echo "shard $s was checked with '$(cat "$f")'"; exit 1; }
done
echo "all $SHARDS shards were checked with this checker"
# the A oleans: about 1.9 kB per class (leaves and splits) of the tree; reserve 2.5 kB + 1 GiB.
# Checker 4 has one class per block, so far less: the 24/49 run (20 235 173 classes) uploaded
# 537 MB of zipped A oleans (about 27 B per class); reserve 1 kB per class + 1 GiB.
n=$(xz -dc data/al/tree-$P-$Q.txt.xz | grep -c '^[SL] ')
if [ "$CHECKER" = 4 ]; then need=$((n + 1048576)); else need=$((n * 25 / 10 + 1048576)); fi
avail=$(df -Pk "out/ALGen/$TAG/" | awk 'NR==2 {print $4}')
df -h / "out/ALGen/$TAG/"; du -sh "out/ALGen/$TAG/"
echo "$n classes: need about $need KiB for the A oleans, $avail KiB available"
[ "$avail" -ge "$need" ] || { echo "not enough disk space for the assembly"; exit 1; }

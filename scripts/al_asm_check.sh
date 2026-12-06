#!/bin/bash
# al_asm_check.sh: before an assembly job of .github/workflows/al.yml (env P Q TAG SHARDS CHECKER
# AL_FORM, AL_NEED = `A1 <job> <jobs>` or `A`, CUR_RUN = this run's id if it checked shards, RUNS =
# ids of earlier runs, GH_TOKEN, GITHUB_REPOSITORY; the generated files in gen/, the oleans already
# there in out/): fetch the K (chunk) oleans this job reads, and only those, from the runs'
# `al-<shard>` artifacts; refuse unless every shard carries a checker marker equal to this
# checkout's checker (Lean does not re-check imported theorems); verify the hashes of the K oleans
# against the shards' sums-<shard>.txt (module form, AL_FORM: every one); check the free disk space
# for the A oleans.
#
# Downloads (each artifact download is retried up to 6 times with a growing pause, AL_RETRY_PAUSE
# seconds times the attempt, default 120: they fail now and then with HTTP 502, or 503 when the
# account's egress is over its limit):
#  - the artifact list of each run (CUR_RUN, then RUNS; a shard checked by several runs is taken
#    from the first), through the REST API;
#  - the markers and sums of each run: `al-marks` (one artifact, from the marks job), else its
#    `alm-<shard>` artifacts; a run with neither (from an earlier version of al.yml) is downloaded
#    whole (`al-*`);
#  - the `al-<shard>` artifacts of the shards that hold the K modules this job reads (found in the
#    sums files): scripts/al_shard.py NEED AL_NEED, for an assemble1 job the K imports of its
#    bottom assembly modules, for the final job those of the modules not yet compiled (none in
#    module form once the assemble1 oleans are in out/; all in classic form).
# A K module that the job reads and that is in no sums file, or not in its shard's artifact, stops
# the job, as does a shard artifact missing from the run that holds the shard's marker.
set -euo pipefail
export LC_ALL=C
R=${GITHUB_REPOSITORY:?}
O="out/ALGen/$TAG"; DL=out/dl   # out/dl: on the same disk as out/ALGen (out may be a link to /mnt)
PAUSE=${AL_RETRY_PAUSE:-120}
mkdir -p "$O"; rm -rf "$DL"; mkdir -p "$DL"; : > "$DL/bytes.txt"
runs=$(echo ${CUR_RUN:-} ${RUNS:-})
[ -n "$runs" ] || { echo "no run with shard oleans (CUR_RUN and RUNS empty)"; exit 1; }

retry() {  # retry WHAT CMD...: run CMD, up to 6 times
  local what=$1 t; shift
  for t in 1 2 3 4 5 6; do
    "$@" && return 0
    [ "$t" = 6 ] && { echo "$what failed 6 times"; return 1; }
    echo "$what failed (try $t), retrying"; sleep $((t * PAUSE))
  done
}
listing() { gh api --paginate "repos/$R/actions/runs/$1/artifacts?per_page=100" \
  --jq '.artifacts[] | select(.expired | not) | "\(.id) \(.name) \(.size_in_bytes)"' > "$DL/list-$1.txt"; }
getzip() {  # getzip ARTIFACT_ID DIR
  rm -rf "$2" "$2.zip"; mkdir -p "$2"
  gh api "repos/$R/actions/artifacts/$1/zip" > "$2.zip" && unzip -q -o "$2.zip" -d "$2" && rm "$2.zip"; }
fetch() {  # fetch RUN NAME DIR: artifact NAME of RUN, unpacked into DIR
  local id size; read -r id size < <(awk -v n="$2" '$2 == n {print $1, $3; exit}' "$DL/list-$1.txt") || true
  [ -n "${id:-}" ] || { echo "run $1 has no artifact $2"; return 1; }
  retry "download of $2 (run $1)" getzip "$id" "$3" || return 1
  echo "$1 $2 $size" >> "$DL/bytes.txt"
}

# 1. the artifact lists, markers and sums of every run
for r in $runs; do
  retry "artifact list of run $r" listing "$r"
  echo "run $r: $(grep -c ' al-[0-9]* ' "$DL/list-$r.txt" || true) shard artifacts"
  if grep -q ' al-marks ' "$DL/list-$r.txt"; then
    fetch "$r" al-marks "$DL/m-$r"
  elif grep -q ' alm-[0-9]* ' "$DL/list-$r.txt"; then
    for a in $(awk '$2 ~ /^alm-[0-9]+$/ {print $2}' "$DL/list-$r.txt"); do fetch "$r" "$a" "$DL/m-$r/$a"; done
  else
    echo "run $r: no markers artifact (an earlier version of al.yml): downloading all its shard artifacts"
    for a in $(awk '$2 ~ /^al-[0-9]+$/ {print $2}' "$DL/list-$r.txt"); do fetch "$r" "$a" "$DL/f-$r/$a"; done
  fi
done
# the run holding each shard: the first (CUR_RUN, then RUNS) with its marker
for r in $runs; do
  { find "$DL/m-$r" "$DL/f-$r" -name 'checker-*.txt' 2>/dev/null || true; } \
    | awk -v r="$r" -v k="$([ -d "$DL/f-$r" ] && echo full || echo part)" \
      '{ n = $0; sub(/.*checker-/, "", n); sub(/\.txt$/, "", n); print n, r, k, $0 }'
done | awk '!seen[$1]++' > "$DL/holder.txt"
while read -r s r kind f; do
  cp "$f" "$O/"; g=$(dirname "$f")/sums-$s.txt; if [ -e "$g" ]; then cp "$g" "$O/"; fi
done < "$DL/holder.txt"

# 2. the checker of every shard
if [ "$CHECKER" = 5 ]; then CK="Collatz/LSA/V2.lean Collatz/LSA/V3.lean Collatz/LSA/V4.lean Collatz/LSA/V5.lean"; V=v5
elif [ "$CHECKER" = 4 ]; then CK="Collatz/LSA/V2.lean Collatz/LSA/V3.lean Collatz/LSA/V4.lean"; V=v4
elif [ "$CHECKER" = 3 ]; then CK="Collatz/LSA/V2.lean Collatz/LSA/V3.lean"; V=v3
elif [ "$CHECKER" = 1 ]; then CK=Collatz/LSA/Basic.lean; V=v1
else CK=Collatz/LSA/V2.lean; V=v2; fi
if [ "${AL_FORM:-classic}" = module ]; then V=${V}m; fi
ck="$V $(cat lean-toolchain $CK | sha256sum | cut -c1-64)"
echo "checker of this run: $ck"
for s in $(seq 0 $((SHARDS - 1))); do
  f="$O/checker-$s.txt"
  test -s "$f" || { echo "shard $s: no checker-$s.txt in runs $runs (shard missing, or checked before markers)"; exit 1; }
  [ "$(cat "$f")" = "$ck" ] || { echo "shard $s was checked with '$(cat "$f")'"; exit 1; }
done
echo "all $SHARDS shards were checked with this checker"

# 3. the K oleans this job reads, the shards holding them (from the sums files), their artifacts
python3 scripts/al_shard.py NEED "gen/ALGen/$TAG/modules.txt" out $AL_NEED \
  | sed 's|\.|/|g; s|$|.olean|' | sort > "$DL/need.txt"
echo "this job ($AL_NEED) reads $(wc -l < "$DL/need.txt") K oleans"
for s in $(seq 0 $((SHARDS - 1))); do
  if [ -e "$O/sums-$s.txt" ]; then awk -v s="$s" '$2 ~ /\.olean$/ {print $2, s}' "$O/sums-$s.txt"; fi
done | sort -k1,1 > "$DL/kmap.txt"
join "$DL/need.txt" "$DL/kmap.txt" | awk '{print $2}' | sort -nu > "$DL/shards.txt"
echo "they are in $(wc -l < "$DL/shards.txt") of the $SHARDS shards"
for s in $(cat "$DL/shards.txt"); do
  read -r _ r kind _ < <(grep "^$s " "$DL/holder.txt")
  [ "$kind" = full ] && continue   # downloaded with its run
  fetch "$r" "al-$s" "$DL/s-$r/al-$s"
  # the artifact's own marker must be the one checked above
  cmp -s "$DL/s-$r/al-$s/checker-$s.txt" "$O/checker-$s.txt" \
    || { echo "shard $s: the marker in al-$s (run $r) differs from the one in its markers artifact"; exit 1; }
done
# into out/ALGen/TAG: the K oleans fetched (runs in order; a shard comes from the run holding it)
for r in $runs; do
  for d in "$DL/s-$r" "$DL/f-$r"; do
    if [ -d "$d" ]; then find "$d" -name '*.olean' -exec mv -n -t "$O" {} +; fi
  done
done
awk '{n++; b += $3} END {printf "downloaded %d artifacts, %.1f MB (zipped)\n", n, b / 1e6}' "$DL/bytes.txt"
# every K olean this job reads must be there
while read -r f; do
  test -s "out/$f" || { echo "missing K olean $f (in no sums file, or not in its shard's artifact)"; exit 1; }
done < "$DL/need.txt"
echo "$(find "$O" -maxdepth 1 -name 'K*.olean' | wc -l) K oleans in $O"

# 4. the K oleans against the hashes their chunk jobs recorded (module form: the exported oleans are
# all the assembly reads of them); in module form every K module of modules.txt must be listed in a
# sums file (a shard without modules has an empty one) and every K olean here must be checked
for s in $(seq 0 $((SHARDS - 1))); do
  f="$O/sums-$s.txt"
  if [ ! -e "$f" ]; then
    [ "${AL_FORM:-classic}" != module ] || { echo "shard $s: no $f"; exit 1; }
    continue
  fi
  awk '$2 ~ /\.olean$/' "$f" | while read -r h p; do if [ -e "out/$p" ]; then echo "$h  $p"; fi; done
done > "$DL/chk.txt"
if [ -s "$DL/chk.txt" ]; then
  (cd out && sha256sum --quiet -c -) < "$DL/chk.txt" || { echo "K oleans differ from their sums files"; exit 1; }
fi
echo "$(wc -l < "$DL/chk.txt") K oleans match their sums files"
if [ "${AL_FORM:-classic}" = module ]; then
  cut -d' ' -f1 "$DL/kmap.txt" | sort -u > "$DL/summed.txt"
  grep -E '^[^ ]*\.K[0-9]+ ' "gen/ALGen/$TAG/modules.txt" | cut -d' ' -f1 | sed 's|\.|/|g; s|$|.olean|' | sort -u \
    | comm -23 - "$DL/summed.txt" > "$DL/unsummed.txt"
  [ ! -s "$DL/unsummed.txt" ] || { echo "K oleans in no sums file:"; head "$DL/unsummed.txt"; exit 1; }
  have=$(find "$O" -maxdepth 1 -name 'K*.olean' | wc -l)
  [ "$have" = "$(wc -l < "$DL/chk.txt")" ] || { echo "K oleans here without a hash in a sums file"; exit 1; }
  echo "every K module is listed in a sums file"
fi
rm -rf "$DL"

# the A oleans: about 1.9 kB per class (leaves and splits) of the tree; reserve 2.5 kB + 1 GiB.
# Checkers 4 and 5 have one class per block, so far less: the 24/49 run (20 235 173 classes) uploaded
# 537 MB of zipped A oleans (about 27 B per class); reserve 1 kB per class + 1 GiB.
n=$(xz -dc data/al/tree-$P-$Q.txt.xz | grep -c '^[SL] ')
if [ "$CHECKER" = 4 ] || [ "$CHECKER" = 5 ]; then need=$((n + 1048576)); else need=$((n * 25 / 10 + 1048576)); fi
avail=$(df -Pk "$O/" | awk 'NR==2 {print $4}')
df -h / "$O/"; du -sh "$O/"
echo "$n classes: need about $need KiB for the A oleans, $avail KiB available"
[ "$avail" -ge "$need" ] || { echo "not enough disk space for the assembly"; exit 1; }

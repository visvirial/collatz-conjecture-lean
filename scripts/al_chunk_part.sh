#!/bin/bash
# al_chunk_part.sh PART | clean: one part of the chunk modules of a shard in the chunks job of
# .github/workflows/al.yml (env TAG SHARD SHARDS CHECKER AL3_MODCOST AL_PARTS CACHE_KEY GH_TOKEN
# GITHUB_REPOSITORY GITHUB_OUTPUT; the checker oleans in core/, the generated files in gen/, the
# oleans of the earlier parts, if any, in out/).
#
# A shard (2-4 hours) is checked in AL_PARTS parts; after each part that compiled anything the
# workflow saves out/ as the cache entry CACHE_KEY-p<part + 1>, so that a re-run of a job whose
# runner was lost restores the latest entry (restore-keys CACHE_KEY-p) and compiles only the modules
# not yet compiled. Only modules whose lean process succeeded within a successful part step are
# ever saved; the check itself is unchanged (scripts/al_build.sh K, AL_PART, AL_SKIP_DONE=1).
#
#   PART: drop the partial entries of this shard older than the newest one (each holds all the
#     oleans of the ones before it), then compile part PART (0..AL_PARTS-1) with the lean processes
#     preferred by the OOM killer over the runner, and report the peak memory of its processes and
#     of the machine; sets the step output new=true if it compiled any module.
#   clean: delete every partial entry of this shard (after its artifacts are uploaded).
set -euo pipefail
R=${GITHUB_REPOSITORY:?}; K=${CACHE_KEY:?}
partials() { gh cache list -R "$R" --key "$K-p" --limit 100 --json key --jq '.[].key' 2>/dev/null \
  | grep -E "^$K-p[0-9]+$" | sort -u || true; }
drop() { gh cache delete "$1" -R "$R" > /dev/null 2>&1 && echo "deleted cache entry $1" || echo "could not delete cache entry $1 (ignored)"; }

if [ "${1:?}" = clean ]; then
  for k in $(partials); do drop "$k"; done
  exit 0
fi
PART=$1
# keep only the newest partial entry (the highest part number)
ks=$(partials)
if [ -n "$ks" ]; then
  top=$(echo "$ks" | sed "s|^$K-p||" | sort -n | tail -n1)
  for k in $ks; do [ "$k" = "$K-p$top" ] || drop "$k"; done
fi
# under memory pressure the kernel kills a lean process (the step fails, the earlier parts stay
# cached) rather than the runner process (a lost runner loses the whole job and its log)
echo 1000 > /proc/self/oom_score_adj || true
( lo=; while :; do a=$(awk '/^MemAvailable:/ {print int($2 / 1024)}' /proc/meminfo)
    if [ -z "$lo" ] || [ "$a" -lt "$lo" ]; then lo=$a; echo "$lo" > out/minavail.txt; fi; sleep 20; done ) &
mon=$!
O=out/ALGen/$TAG
if [ "$CHECKER" = 3 ] || [ "$CHECKER" = 4 ] || [ "$CHECKER" = 5 ]; then export AL_MODCOST=$AL3_MODCOST; fi
rc=0
AL_PART="$PART $AL_PARTS" AL_SKIP_DONE=1 AL_TIME=1 AL_LEAN_PATH=$PWD/core \
  scripts/al_build.sh gen "$TAG" out 4 K "$SHARD" "$SHARDS" || rc=$?
kill "$mon" 2> /dev/null || true
# the lean processes of this part: the slowest and the largest
if [ -s "out/todo-$TAG.txt" ]; then
  while read -r m; do f="out/$(echo "$m" | tr . /).olean.time"
    [ -s "$f" ] && echo "${m##*.} $(tail -n1 "$f")"; done < "out/todo-$TAG.txt" > out/part-times.txt || true
  echo "lean processes: $(wc -l < out/part-times.txt); slowest:"; sort -k2 -rn out/part-times.txt | head -n3
  echo "largest:"; sort -k4 -rn out/part-times.txt | head -n3
  echo "lowest MemAvailable of the runner during this part: $(cat out/minavail.txt 2> /dev/null || echo ?) MB"
  [ "$rc" = 0 ] && echo "new=true" >> "$GITHUB_OUTPUT"
fi
exit "$rc"

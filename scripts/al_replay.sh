#!/bin/bash
# al_replay.sh GENDIR TAG OLEANDIR JOBS [K|A|F|ALL]
# Kernel replay and axiom audit of a compiled AL check (scripts/gen_al.py, scripts/al_build.sh),
# e.g. of the oleans of an al.yml run: the `al-*`, `alx-*`, `asm-*` and `asmx-*` artifacts unpacked into
# OLEANDIR/ALGen/TAG, then `scripts/al_build.sh GENDIR TAG OLEANDIR 2 A` (compiles only Final and
# the claim check, whose #guard_msgs audits must pass), then this script. Run from the repository
# root after `lake build Collatz.LongStopAL4 Collatz.LongStopALCor alcheck` (the library of the
# checker; LongStopAL, AL2, AL3 for checkers 1-3, LongStopAL5 for checker 5). JOBS processes run in
# parallel.
#
# The form (module or classic) is read from the header of GENDIR/ALGen/TAG/Final.lean. Before
# anything runs, every module of modules.txt (and the claim check, if present) must be complete:
#   module form:  M.olean, M.olean.server and M.olean.private (stock `leanchecker` on a module whose
#                 .olean.server or .olean.private is missing replays only the exported statements
#                 and exits 0 without checking any proof, so the script refuses);
#   classic form: M.olean, and no other part.
# Every OLEANDIR/ALGen/TAG/sums-*.txt (sha256 of the parts, written by the chunk jobs) is verified
# with `sha256sum -c`: the replayed private parts are those of the exported .olean files that the
# assembly used. AL_REQUIRE_SUMS=1 also requires every part of every K module to be listed.
#   K: `leanchecker ALGen.TAG.Kxxxxx` (one process per module; replays the private part against the
#      imports loaded in full), then `alcheck` (scripts/ALCheck.lean: the three parts, consistency
#      of the exported part with the private one, declaration kinds, axiom audit), 8 per process
#      (AL_ALCHECK_BATCH);
#   A: the same for the assembly modules, one process each;
#   F: Final and the claim check: `alcheck --replay` (the imports loaded as a `module` compile loads
#      them: the exported parts of the A modules, no K olean), plus stock `leanchecker` on Final in
#      classic form or with AL_FINAL_LEANCHECKER=1 (it loads every K and A olean in full);
#   ALL: all three, then the closure check: every generated module imported by an audited module
#      is itself audited (the audit of a module stops at constants of other generated modules).
# Results (resumable: modules with status 0 in a result file are skipped) in OLEANDIR/replay-TAG/:
# res-leanchecker.txt and res-alcheck.txt (`<module> <status> <seconds>`; for alcheck the seconds of
# its whole batch), alcheck.txt (its OK and
# FAIL lines), log/.
#
# What a pass relies on (trusted, not checked here): the Lean toolchain (olean reader, kernel,
# `leanchecker`, and `alcheck` built from scripts/ALCheck.lean with it); the library and Mathlib
# oleans on the `lake env` path, built locally (their proofs are not replayed; the axiom lists Lean
# stored in them are used for library constants); GENDIR (its modules.txt names the modules to
# check, its Final.lean is compiled locally); and this script's bookkeeping. Not trusted: every
# generated olean (K, A, Final, claim check), including the axiom lists Lean stores in them. Note
# that `#print axioms`, so the `#guard_msgs` audits of Final and the claim check, reads those stored
# lists for imported declarations (in classic form too): a chunk olean whose proof uses `sorry` and
# whose stored list omits `sorryAx` passes `leanchecker` and Final's audit; `alcheck` rejects it,
# also when a generated olean stores a list for a constant of another module (`sorryAx ↦ []`):
# alcheck uses only the list stored by the module that defines the constant.
set -euo pipefail
GEN=$1; TAG=$2; OUT=$3; JOBS=$4; WHAT=${5:-ALL}
LIST=$GEN/ALGen/$TAG/modules.txt
D=$OUT/ALGen/$TAG; R=$OUT/replay-$TAG
mkdir -p "$R/log"
if [ "$(head -n1 "$GEN/ALGen/$TAG/Final.lean")" = module ]; then FORM=module; else FORM=classic; fi
# (without the caller's LEAN_PATH: `lake env` would put it first, and other oleans could be found)
export LEAN_PATH="$(env -u LEAN_PATH lake env printenv LEAN_PATH):$(realpath "$OUT")"
ALCHECK=$(realpath .lake/build/bin/alcheck)
test -x "$ALCHECK" || { echo "build alcheck first: lake build alcheck"; exit 1; }
echo "form $FORM; $(wc -l < "$LIST") modules in modules.txt"

# completeness: refuse before running anything
mods=$(cut -d' ' -f1 "$LIST")
C=$D/../../ClaimCheck_$TAG.olean
[ -s "$C" ] && mods="$mods ClaimCheck_$TAG"
missing=0
for m in $mods; do
  o=$OUT/$(echo "$m" | tr . /).olean
  if [ "$FORM" = module ]; then
    for f in "$o" "$o.server" "$o.private"; do test -s "$f" || { echo "missing $f"; missing=$((missing + 1)); }; done
  else
    test -s "$o" || { echo "missing $o"; missing=$((missing + 1)); }
    for f in "$o.server" "$o.private"; do test -e "$f" && { echo "unexpected $f (classic form)"; missing=$((missing + 1)); }; done
  fi
done
[ "$missing" = 0 ] || { echo "REFUSED: $missing olean parts missing or unexpected; nothing was replayed"; exit 1; }
nsums=0
for s in "$D"/sums-*.txt; do
  [ -e "$s" ] || continue
  [ -s "$s" ] || continue  # a shard without modules (more shards than chunk modules)
  (cd "$OUT" && sha256sum --quiet -c -) < "$s" || { echo "REFUSED: hashes of $s do not match"; exit 1; }
  nsums=$((nsums + 1))
done
echo "all olean parts present; $nsums sums files verified"
if [ "${AL_REQUIRE_SUMS:-0}" = 1 ]; then
  cat "$D"/sums-*.txt 2>/dev/null | awk '{print $2}' | sort -u > "$R/summed.txt"
  for m in $(grep -E '^[^ ]*\.K[0-9]+ ' "$LIST" | cut -d' ' -f1); do
    o=$(echo "$m" | tr . /).olean
    for f in "$o" "$o.server" "$o.private"; do
      [ "$FORM" = classic ] && [ "$f" != "$o" ] && continue
      grep -qxF "$f" "$R/summed.txt" || { echo "REFUSED: $f not in any sums file"; exit 1; }
    done
  done
fi

# leanchecker on one module: "<module> <status> <seconds>" in $R/res-leanchecker.txt
lc() {
  local s e; s=$(date +%s.%N)
  set +e; nice -n 19 leanchecker "$1" > "$R/log/$1.leanchecker.txt" 2>&1; e=$?; set -e
  echo "$1 $e $(echo "$(date +%s.%N) - $s" | bc)" >> "$R/res-leanchecker.txt"
}
# alcheck on a batch of modules (log named after the first); status 0 for the modules it printed
# OK for, 1 for the others (also if it crashed)
ac() {
  local s e m t; s=$(date +%s.%N)
  set +e; nice -n 19 "$ALCHECK" --form "$FORM" --gen "ALGen.$TAG" ${AC_OPTS:-} "$@" > "$R/log/$1.alcheck.txt" 2>&1; set -e
  t=$(echo "$(date +%s.%N) - $s" | bc)
  for m in "$@"; do
    if grep -q "^OK $m " "$R/log/$1.alcheck.txt"; then e=0; else e=1; fi
    echo "$m $e $t" >> "$R/res-alcheck.txt"
  done
}
export -f lc ac; export R ALCHECK FORM TAG
touch "$R/res-leanchecker.txt" "$R/res-alcheck.txt"
todo() {  # modules matching $2 without a status-0 line in res-$1.txt
  awk '$2 == 0 {print $1}' "$R/res-$1.txt" | sort -u > "$R/skip.txt"
  echo "$mods" | tr ' ' '\n' | grep -E "$2" | grep -vxFf "$R/skip.txt" || true
}
stage() {  # stage NAME REGEX BATCH: leanchecker per module, then alcheck in batches
  todo leanchecker "$2" > "$R/todo.txt"
  echo "$1: leanchecker on $(wc -l < "$R/todo.txt") modules"
  xargs -r -P "$JOBS" -I{} bash -c 'lc "{}"' < "$R/todo.txt"
  todo alcheck "$2" > "$R/todo.txt"
  echo "$1: alcheck on $(wc -l < "$R/todo.txt") modules"
  xargs -r -P "$JOBS" -n "$3" bash -c 'ac "$@"' _ < "$R/todo.txt"
}
# K modules per alcheck process (AL_ALCHECK_BATCH, default 8): a process never frees the oleans it
# has read, and loads the imports again for every module (classic form, 28/59: about 0.4 GB more per
# K module, so 3 GB for 8)
if [ "$WHAT" = K ] || [ "$WHAT" = ALL ]; then stage K "\.K[0-9]+$" "${AL_ALCHECK_BATCH:-8}"; fi
if [ "$WHAT" = A ] || [ "$WHAT" = ALL ]; then stage A "\.A[0-9]+$" 1; fi
if [ "$WHAT" = F ] || [ "$WHAT" = ALL ]; then
  if [ "$FORM" = classic ] || [ "${AL_FINAL_LEANCHECKER:-0}" = 1 ]; then
    todo leanchecker "\.Final$" | while read -r m; do lc "$m"; done
  fi
  for m in $(todo alcheck "(\.Final|^ClaimCheck_.*)$"); do AC_OPTS=--replay ac "$m"; done
fi
cat "$R"/log/*.alcheck.txt > "$R/alcheck.txt" 2>/dev/null || true
# summary (ALL): every K and A module passed leanchecker, every module alcheck (Final and the
# claim check with --replay), and every generated import of an audited module is audited
fail=0
grep "^FAIL" "$R/alcheck.txt" && fail=1
if [ "$WHAT" = ALL ]; then
  for m in $mods; do
    case $m in *.K[0-9]*|*.A[0-9]*)
      grep -q "^$m 0 " "$R/res-leanchecker.txt" || { echo "leanchecker did not pass: $m"; fail=1; }
      grep -q "^OK $m " "$R/alcheck.txt" || { echo "alcheck did not pass: $m"; fail=1; };;
    *) grep -q "^OK $m .* replay=yes " "$R/alcheck.txt" || { echo "alcheck --replay did not pass: $m"; fail=1; };;
    esac
  done
  awk '$1 == "OK" {ok[$2] = 1; for (i = 3; i <= NF; i++) if ($i ~ /^imports=/) imp[$2] = substr($i, 9)}
    END {for (m in imp) {n = split(imp[m], a, ","); for (i = 1; i <= n; i++) if (a[i] != "" && !(a[i] in ok)) {print "not audited: " a[i] " (imported by " m ")"; bad = 1}}
      exit bad}' "$R/alcheck.txt" || fail=1
  if [ "$fail" = 0 ]; then echo "REPLAY PASSED for $TAG ($FORM form): $(echo "$mods" | wc -w) modules"
  else echo "REPLAY FAILED for $TAG"; fi
fi
exit $fail

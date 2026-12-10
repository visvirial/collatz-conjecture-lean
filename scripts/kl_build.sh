#!/bin/bash
# kl_build.sh: compile the generated Krasikov-Lagarias certificate of a level K
# (scripts/krasikov_kl.py --lib KLGen --big T; .github/workflows/kl.yml) with plain `lean -o`.
# Lean names a module after its path below the working directory, so the generated files are
# compiled from inside GEN.
#
#   kl_build.sh core CORE
#       Collatz/Defs.lean and Collatz/KLDefs.lean (core Lean only) into CORE; writes CORE/checker.txt,
#       the hash of the toolchain and of these two sources (the checker every row is checked with).
#   kl_build.sh table GEN OUT CORE K JOBS
#       the table modules KLGen/KL<K>/T*.lean (JOBS at a time), then KLGen/KL<K>/Table.lean.
#   kl_build.sh check GEN OUT CORE K JOBS LIST
#       the piece modules named in the file LIST (P00, P01, ...; JOBS at a time) whose .olean is not
#       in OUT yet. Each lean process is preferred by the OOM killer over the runner and writes its
#       .olean through a temporary name, so OUT only ever holds complete oleans of successful
#       processes; its time and peak memory go to OUT/KLGen/KL<K>/<module>.time. A failed module
#       does not stop the others; the command fails at the end.
#   kl_build.sh asm GEN OUT K U V
#       (inside `lake env`, with Collatz.KrasikovKL and Collatz.KLClaims built) the assembly
#       KLGen/KrasikovKL<K>.lean, then a check file from a fixed template: the axiom audit of the
#       generated theorem, and that it proves Collatz.KLClaims.kl<K>_<U>_<V> (written by hand in
#       Collatz/KLClaims.lean) with its own audit. The pieces and the table come from OUT,
#       everything else from the Lake build.
set -euo pipefail
LOPTS=(-DautoImplicit=false -DrelaxedAutoImplicit=false)
# GNU time if available (peak memory), else bash's SECONDS
tm() { if [ -x /usr/bin/time ]; then /usr/bin/time -f "%e s %M KB" "$@"; else
  local s=$SECONDS r=0; "$@" || r=$?; echo "$((SECONDS - s)) s ? KB" >&2; return $r; fi; }
export -f tm
abs() { mkdir -p "$(dirname "$1")"; echo "$(cd "$(dirname "$1")" && pwd)/$(basename "$1")"; }

case "${1:?}" in
core)
  C=${2:?}; mkdir -p "$C/Collatz"
  lean "${LOPTS[@]}" -o "$C/Collatz/Defs.olean" Collatz/Defs.lean
  LEAN_PATH="$C" lean "${LOPTS[@]}" -o "$C/Collatz/KLDefs.olean" Collatz/KLDefs.lean
  echo "kl-checker $(cat lean-toolchain Collatz/Defs.lean Collatz/KLDefs.lean | sha256sum | cut -c1-64)" \
    > "$C/checker.txt"
  cat "$C/checker.txt"
  ;;
table)
  G=${2:?}; O=$(abs "${3:?}"); C=$(abs "${4:?}"); K=${5:?}; J=${6:?}
  D=KLGen/KL$K; mkdir -p "$O/$D"
  export LEAN_PATH="$C:$O" O D
  cd "$G"
  ls "$D"/T[0-9]*.lean | xargs -n1 basename | sed 's/\.lean$//' | xargs -P "$J" -I{} bash -c '
    tm lean -o "$O/$D/{}.olean" "$D/{}.lean" 2> "$O/$D/{}.time" || { cat "$O/$D/{}.time"; echo "table module {} FAILED"; exit 255; }
    echo "{}: $(tail -n1 "$O/$D/{}.time")"'
  tm lean -o "$O/$D/Table.olean" "$D/Table.lean" 2> "$O/$D/Table.time" || { cat "$O/$D/Table.time"; echo "Table FAILED"; exit 1; }
  echo "Table: $(tail -n1 "$O/$D/Table.time")"
  du -sh "$O/$D"
  ;;
check)
  G=${2:?}; O=$(abs "${3:?}"); C=$(abs "${4:?}"); K=${5:?}; J=${6:?}; LIST=$(abs "${7:?}")
  D=KLGen/KL$K; mkdir -p "$O/$D" "$O/tmp"
  export LEAN_PATH="$C:$O" O D
  cd "$G"
  todo=$(while read -r m; do [ -s "$O/$D/$m.olean" ] || echo "$m"; done < "$LIST")
  echo "$(echo "$todo" | grep -c . || true) of $(wc -l < "$LIST") modules to check"
  [ -n "$todo" ] || exit 0
  echo "$todo" | xargs -P "$J" -I{} bash -c '
    echo 1000 > /proc/self/oom_score_adj 2> /dev/null || true
    rm -f "$O/tmp/{}.olean"
    if tm lean -o "$O/tmp/{}.olean" "$D/{}.lean" > "$O/tmp/{}.log" 2> "$O/tmp/{}.time" && ! [ -s "$O/tmp/{}.log" ]; then
      mv "$O/tmp/{}.time" "$O/$D/{}.time"; mv "$O/tmp/{}.olean" "$O/$D/{}.olean"
      echo "{}: $(tail -n1 "$O/$D/{}.time")"
    else
      cat "$O/tmp/{}.log" "$O/tmp/{}.time"; echo "module {} FAILED"; exit 1
    fi' || { echo "some modules FAILED (the others were checked)"; exit 1; }
  ;;
asm)
  G=${2:?}; O=$(abs "${3:?}"); K=${4:?}; U=${5:?}; V=${6:?}
  M=KLGen/KrasikovKL$K; T=Collatz.card_reachesOne_ge_rpow_kl$K; CL=Collatz.KLClaims.kl${K}_${U}_${V}
  grep -q "^def kl${K}_${U}_${V} " Collatz/KLClaims.lean ||
    { echo "no hand-written claim kl${K}_${U}_${V} in Collatz/KLClaims.lean"; exit 1; }
  export LEAN_PATH="$O:${LEAN_PATH:?run inside lake env}"
  cd "$G"
  tm lean -o "$O/$M.olean" "$M.lean" > "$O/asm.log" 2> "$O/asm.time" ||
    { cat "$O/asm.log" "$O/asm.time"; echo "assembly FAILED"; exit 1; }
  cat "$O/asm.log"; echo "assembly: $(tail -n1 "$O/asm.time")"
  # the axiom audit and the claim check, from this fixed template only
  {
    echo "import ${M//\//.}"
    echo "import Collatz.KLClaims"
    echo
    echo "/--"
    echo "info: '$T' depends on axioms: [propext, Classical.choice, Quot.sound]"
    echo "-/"
    echo "#guard_msgs in"
    echo "#print axioms $T"
    echo
    echo "theorem claim_check : $CL := $T"
    echo
    echo "/--"
    echo "info: 'claim_check' depends on axioms: [propext, Classical.choice, Quot.sound]"
    echo "-/"
    echo "#guard_msgs in"
    echo "#print axioms claim_check"
    echo
    echo "#print $CL"
    echo "#print Collatz.KLClaims.CardBound"
    echo "#check @$T"
  } > ClaimCheck.lean
  cat ClaimCheck.lean
  tm lean ClaimCheck.lean > "$O/claim.log" 2> "$O/claim.time" ||
    { cat "$O/claim.log" "$O/claim.time"; echo "claim check FAILED"; exit 1; }
  echo "--- output:"; cat "$O/claim.log"; echo "claim check: $(tail -n1 "$O/claim.time")"
  if grep -qiE "error|warning|sorry" "$O/claim.log"; then echo "claim check FAILED"; exit 1; fi
  echo "claim check passed: $T proves $CL (axiom audits included)"
  ;;
*) echo "unknown command $1"; exit 1 ;;
esac

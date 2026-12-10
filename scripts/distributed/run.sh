#!/bin/bash
# run.sh WORKDIR HOST:N [HOST:N ...]
# Compile every chunk module CollatzBig/{Res,Cyc,Cst,Ext,ExtCyc}*.lean in parallel, e.g.
#   scripts/distributed/run.sh /tmp/big local:8 buildhost:24
# With QUEUE=FILE, compile the modules listed there instead (paths relative to CollatzBig/,
# e.g. QUEUE=CollatzBig/B40/queue.txt for the 2^40 verification; remote hosts then only need
# scripts/big40_setup.sh, see scripts/akash/README.md).
# Remote hosts need a copy of the project (rsync without .lake) with
# `lake build Collatz.Defs Collatz.ExtDefs Collatz.CoeffStopDefs`.
# Afterwards copy the remote CollatzBig/*.olean back and run scripts/assemble_big.sh and
# scripts/assemble_ext.sh.
set -e
W=$1; shift
D=$(cd "$(dirname "$0")" && pwd)
PROJ=${PROJ:-$(cd "$D/../.." && pwd)}
mkdir -p "$W/out" "$PROJ/.lake/build/lib/lean/CollatzBig"; : > "$W/log"; touch "$W/queue.lock"
if [ -n "${QUEUE:-}" ]; then
  grep -v '^$' "$QUEUE" > "$W/queue"
else
  (cd "$PROJ/CollatzBig" && ls | grep -E "^(Res|Cyc|Cst|Ext[0-9]|ExtCyc)[0-9A-Za-z]*\\.lean$" | sed 's/\.lean$//') > "$W/queue"
fi
for d in $(xargs -n1 dirname < "$W/queue" | sort -u); do
  mkdir -p "$W/out/$d" "$PROJ/.lake/build/lib/lean/CollatzBig/$d"
done
echo "$(wc -l < "$W/queue") jobs"
id=0
for spec in "$@"; do
  host=${spec%%:*}; n=${spec##*:}
  for _ in $(seq 1 "$n"); do
    nohup "$D/worker.sh" "$W" "$host" "$id" > /dev/null 2>&1 &
    id=$((id + 1))
  done
done
echo "$id workers started; monitor with scripts/distributed/watch.sh $W"

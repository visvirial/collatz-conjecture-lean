#!/bin/bash
# big40_setup.sh: compile, with plain `lean -o` and without Mathlib, the four modules that the
# generated chunk modules CollatzBig/B40/*.lean import (Collatz.Defs, Collatz.ExtDefs,
# Collatz.Big40Defs, Collatz.Big40Chunk). For build hosts that only compile chunks (GitHub
# runners, rented machines). Do not run it in a checkout that uses `lake build`: the oleans have
# no Lake traces, so Lake would rebuild them.
set -euo pipefail
cd "$(dirname "$0")/.."
LEAN=${LEAN:-lean}
O=.lake/build/lib/lean
mkdir -p "$O/Collatz" "$O/CollatzBig/B40"
for m in Defs ExtDefs Big40Defs Big40Chunk; do
  LEAN_PATH=$O "$LEAN" -DautoImplicit=false -o "$O/Collatz/$m.olean" "Collatz/$m.lean"
done
echo "chunk prerequisites compiled in $O"

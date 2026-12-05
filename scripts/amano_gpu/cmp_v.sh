#!/bin/bash
# cmp_v.sh GPU_OUT REF_OUT : full diff after removing the two timestamped C lines.
# Fails if either file is missing/empty, has no F line, or if they differ.
g=$1; r=$2
for f in "$g" "$r"; do
  if [ ! -s "$f" ]; then echo "FAIL missing/empty $f"; exit 1; fi
  if ! grep -q '^F ' "$f"; then echo "FAIL no F lines in $f"; exit 1; fi
done
if diff <(grep -v -E '^C (From|Elapsed)' "$g") <(grep -v -E '^C (From|Elapsed)' "$r") > /dev/null; then
  echo "IDENTICAL $(grep -vc -E '^C (From|Elapsed)' "$g") lines: $g vs $r"; exit 0
else
  echo "DIFFER $g vs $r"; diff <(grep -v -E '^C (From|Elapsed)' "$g") <(grep -v -E '^C (From|Elapsed)' "$r") | head -5; exit 1
fi

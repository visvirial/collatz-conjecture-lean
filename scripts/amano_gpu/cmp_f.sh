#!/bin/bash
# cmp_f.sh GPU_OUT REF_OUT : diff of the F lines plus the "C [" sum line.
# Fails (exit 1) if either file is missing or has no F line, or if they differ.
g=$1; r=$2
for f in "$g" "$r"; do
  if [ ! -s "$f" ]; then echo "FAIL missing/empty $f"; exit 1; fi
  if ! grep -q '^F ' "$f"; then echo "FAIL no F lines in $f"; exit 1; fi
  if ! grep -q '^C \[' "$f"; then echo "FAIL no C-sum line in $f"; exit 1; fi
done
if diff <(grep -E '^(F |C \[)' "$g") <(grep -E '^(F |C \[)' "$r") > /dev/null; then
  echo "IDENTICAL $(grep -c '^F ' "$g") F lines: $g vs $r"; exit 0
else
  echo "DIFFER $g vs $r"; diff <(grep -E '^(F |C \[)' "$g") <(grep -E '^(F |C \[)' "$r") | head -5; exit 1
fi

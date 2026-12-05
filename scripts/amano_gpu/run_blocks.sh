#!/bin/bash
# run_blocks.sh : process the blocks listed in blocks.txt (re-read after every block, so it can be edited
# while running). Block b = roots [b*BS, b*BS+BS) of l15.txt. A block is done when out/b.txt has the
# "C [" trailer and amano_gpu returned 0. Touch STOP to stop after the current block.
# Layout: $W/src/amano_gpu, $W/data (l15.txt, ex6/10/14/16.txt), $W/full (blocks.txt, out/, err/).
W=${AMANO_WORK:-$HOME/tmp/collatz/amano-gpu}; F=$W/full; BS=${AMANO_BLOCK:-4096}
export AMANO_DATA_DIR=$W/data
mkdir -p $F/out $F/err; cd $F
while :; do
  [ -e STOP ] && { echo "$(date +%F_%T) STOP"; exit 0; }
  b=""
  for x in $(cat blocks.txt); do
    [ -s out/$x.txt ] && grep -q '^C \[' out/$x.txt && continue
    [ -e out/$x.bad ] && continue
    b=$x; break
  done
  [ -z "$b" ] && { echo "$(date +%F_%T) ALL_DONE"; exit 0; }
  t0=$SECONDS
  timeout 6h $W/src/amano_gpu $((b*BS)) $BS > out/$b.tmp 2> err/$b.err; rc=$?
  if [ $rc = 0 ] && grep -q '^C \[' out/$b.tmp; then mv out/$b.tmp out/$b.txt; gzip -f err/$b.err
    echo "$(date +%F_%T) done $b $((SECONDS-t0)) s $(grep -c '^F ' out/$b.txt) F"
  else
    n=$(cat out/$b.fails 2>/dev/null || echo 0); n=$((n+1)); echo $n > out/$b.fails
    echo "$(date +%F_%T) FAIL $b rc=$rc try $n: $(grep -E 'GUARD|FATAL|error|STALL' err/$b.err | head -2 | tr '\n' ' ')"
    cp err/$b.err err/$b.err.fail$n
    [ $n -ge 2 ] && touch out/$b.bad
    sleep 10
  fi
done

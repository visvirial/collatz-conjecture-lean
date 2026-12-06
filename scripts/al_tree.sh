#!/bin/bash
# al_tree.sh: make data/al/tree-$P-$Q.txt.xz available (env P Q; GH_TOKEN, GITHUB_REPOSITORY for a
# release download). A tree over GitHub's 100 MB file limit is committed either as
# tree-P-Q.txt.xz.part* or, when too large for the repository, kept as an asset of the release
# named in tree-P-Q.txt.xz.release; either way its sha256 is committed in tree-P-Q.txt.xz.sha256.
set -euo pipefail
t=data/al/tree-$P-$Q.txt.xz
[ -f "$t" ] && exit 0
if [ -f "$t.part00" ]; then
  cat "$t".part* > "$t"
elif [ -f "$t.release" ]; then
  tag=$(cat "$t.release")
  for i in 1 2 3 4 5 6; do
    gh release download "$tag" -R "$GITHUB_REPOSITORY" -p "tree-$P-$Q.txt.xz" -D data/al --clobber && break
    [ "$i" = 6 ] && { echo "download of $t from release $tag failed 6 times"; exit 1; }
    echo "download of $t failed (try $i), retrying"; sleep $((i * 60))
  done
else
  echo "no tree $t"; exit 1
fi
sha256sum -c "$t.sha256"

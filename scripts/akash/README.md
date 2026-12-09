# Compiling the 2^40 chunks on rented machines (Akash)

The chunk modules `CollatzBig/B40/*.lean` import only four Mathlib-free modules, so a build host
needs the Lean toolchain and `scripts/big40_setup.sh`, nothing else.

1. Deploy `big40.sdl.yaml` (fill in the public key and the commit; choose `cpu`/`memory` from the
   actual bids: about 3 GB per parallel `lean` process, so 64 GiB hosts run about 20 processes).
   The container clones the repository, installs the toolchain, runs `scripts/big40_setup.sh`
   and starts `sshd`.
2. Benchmark the host before use (single-thread and all-core speed, network); drop slow hosts.
3. From a local checkout of the same commit (with `lake build Collatz` done), run
   ```sh
   QUEUE=CollatzBig/B40/queue.txt REMOTE_PROJ=collatz-work/proj \
     TOOLCHAIN=.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean \
     scripts/distributed/run.sh WORKDIR host1:20 host2:20
   scripts/distributed/watch.sh WORKDIR
   ```
   (`HOST` is an ssh alias with the forwarded port; the worker requeues jobs after ssh errors.)
   Several hosts can share one queue.
4. Copy the oleans back (`rsync host:collatz-work/proj/.lake/build/lib/lean/CollatzBig/B40/
   .lake/build/lib/lean/CollatzBig/B40/`), close the leases, and assemble locally:
   `scripts/assemble_big.sh` (the 2^32 base) and `scripts/big40_build.sh Big40 B40`
   (skips the compiled modules, then compiles `CollatzBig.Big40` and its axiom audit).

Each module is about 25 minutes of single-thread kernel time on a fast desktop CPU (512
declarations of about 3 s); `scripts/plan40.c` prints the cost model.

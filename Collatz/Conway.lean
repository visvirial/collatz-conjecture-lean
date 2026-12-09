import Collatz.Conway.GenCollatz
import Collatz.Conway.Machine
import Collatz.Conway.PrimrecCompile
import Collatz.Conway.Fractran
import Collatz.Conway.Undecidable
import Collatz.Conway.Uniform

/-!
# Conway's theorem: undecidability of the generalized Collatz problem

Main results:
* `Conway.exists_genCollatz_undecidable`: there is a generalized Collatz map
  `g n = a (n % p) * n` for which "does the orbit of `n` reach `1`?" is undecidable.
* `Conway.genCollatz_reach_one_undecidable`: the uniform problem (map given as coefficient list,
  plus a start value) is undecidable.

Route: `ComputablePred.halting_problem` → primitive recursive step-bounded evaluation
(`Code.evaln`) → `Nat.Primrec'` compiled to counter programs → one unbounded search loop →
FRACTRAN-style prime encoding as a generalized Collatz map.
-/

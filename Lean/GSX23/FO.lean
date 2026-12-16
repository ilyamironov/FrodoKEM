import FO.AdaptiveBits
import FO.TreeSparse
import FO.Standard
import FO.NoDecap
import FO.Sparse
import FO.Reverse
import FO.Prices
import FO.PulseIso

/-!
# Explicit rejection from a passive challenge

The main entry points are `FO.Poly.polynomial_security` in `FO.Polytime`
and `FO.Poly.polynomial_family` in `FO.Prices`. The logical simulation,
its reversible implementation, and the query-only results are all
reachable from this module for kernel replay.
-/

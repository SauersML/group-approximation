---
rg: 2
id: op-squarepeg-wild-index-always-zero
kind: claim
title: No odd number of squares is ever lost at the wild points of a Jordan curve without small squares
refuted_by: [op-squarepeg-spiral-loses-odd-count]
---
**Statement (false).** For every Jordan curve `J` that has no cyclic square of size `<= e0` for some `e0 > 0`, the index `i_J(B)` of its wild set, defined in
`op-squarepeg-local-index-of-wild-set`, is `0`.

This is what a proof of the square peg problem by counting squares mod 2 and controlling only the wild points would need. It is refuted by
`op-squarepeg-spiral-loses-odd-count`: for the curve `J` of item 3 there, `I_e(J) = 0` for small `e`, so `i_J(B) = 1 + I_e(J) = 1`. The curve has finite length and
one wild point.

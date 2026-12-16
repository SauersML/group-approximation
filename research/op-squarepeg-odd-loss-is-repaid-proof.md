---
rg: 2
id: op-squarepeg-odd-loss-is-repaid-proof
kind: route
title: The number of squares is even by the index theorem and not zero by the theorem of Asano and Ike
target: op-squarepeg-odd-loss-is-repaid
requires: [op-squarepeg-local-index-of-wild-set, op-squarepeg-liouville-regular, op-squarepeg-mod2-count-lemma, op-squarepeg-spiral-loses-odd-count]
---
By `op-squarepeg-liouville-regular`, item 1 with `theta = pi/2`, `J` has an inscribed square. If it has a crossed one, we are in case 1. Otherwise it has a cyclic square, and by hypothesis all its cyclic squares have size `> e0`.

By item 2 of `op-squarepeg-local-index-of-wild-set`, `I_{e0}(J) = 1 + i_J(B) = 0`. By item 1 of `op-squarepeg-mod2-count-lemma` the count is additive over disjoint open and closed parts of the zero set. If there is only one cyclic
square, the zero set in `Y/(Z/4)` is one point and `I_{e0}(J) = 0` is its local multiplicity: case 3. Otherwise there are at least two: case 2.

For the last sentence: by `op-squarepeg-spiral-loses-odd-count`, item 3, such a curve has finite length, so it is Liouville regular (item 2 of `op-squarepeg-liouville-regular`); it has no small cyclic squares, and `I_e(J) = 0` for all small `e > 0`, so
`i_J(B) = 1`. QED.

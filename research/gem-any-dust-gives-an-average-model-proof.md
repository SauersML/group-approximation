---
rg: 2
id: gem-any-dust-gives-an-average-model-proof
kind: route
title: If the dust were thick everywhere on the part where c is -1, that part would be dust itself
target: gem-any-dust-gives-an-average-model
requires: []
---
The complete proof is in the sections "Proof of 1 => 2" and "2 => 1" of `gem-any-dust-gives-an-average-model`. Its steps:

1. **Lifting.** Every element of `U(A/J)` is the class of a family of unitary matrices, and `c` is the class of a family `h` with `h = h*`, `h^2 = 1`. Let `p = (1-h)/2`. It is not in `J`, since `f(c) != 1`.
2. **The one idea.** If `z >= 0` is in `J`, then for every `e > 0` there is an index at which the average of `z` over the space of `p` is less than `e`. Otherwise a fixed share of the eigenvalues of `p z p` would be large at every index, and `p` would be a sum of a fixed number of pieces, each of which is dust.
3. **Cutting.** Apply this to the sum of the squares of finitely many errors, and cut all matrices down to the space of `p` at the index found. There `c` is `-1`, and all these errors are small on average.
4. **Repairing.** Replace the cut matrices by their unitary parts, and those of elements of order two by self-adjoint ones. This costs a fixed multiple of the error.
5. **The other direction** takes for `J` the sequences that tend to `0` on average.

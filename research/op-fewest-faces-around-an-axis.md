---
rg: 2
id: op-fewest-faces-around-an-axis
kind: claim
title: The least number of faces of a centrally symmetric polytope with several groups of mirrors around one axis; for two threefold axes it is 267, attained by a twisted prism
---
**Statement.** Faces are nonempty and a polytope is a face of itself. Let `W` be a finite reflection group on `R^d` whose fixed space is a line, with irreducible components `W_1, …, W_q`, each of one of the types

`A_1`, `A_3`, `B_n`, `D_n` (`n >= 4`), `H_3`, `F_4`, `H_4`, `I_2(p)` (`p >= 3`; `I_2(3) = A_2`).

For `W_i = I_2(p)` with `p` odd let `A_i = 2p + 1` and `B_i = 4p + 1`. For all others let `A_i = B_i` be the least number of faces of a polytope with the mirrors of `W_i`: `3` for `A_1`, `27` for `A_3`, `3^n` for `B_n` and `D_n`, `2p + 1` for `I_2(p)` with `p` even, and `63`, `241`, `2641` for `H_3`, `F_4`, `H_4`.

Then the least number of faces of a `W`-invariant polytope `P = -P` with interior points is exactly

`2 A_1A_2…A_q + B_1B_2…B_q`.

**Attained by** `Q × R`. Here `R` is the product of the cubes and regular polytopes of the components with `A_i = B_i`, and `Q` is the twisted prism over the product `K` of the regular `p`-gons of the others: the convex hull of `K` at height `1` and of `-K` at height `-1`.

**Examples.** Two threefold groups around an axis (`d = 5`): `2·49 + 169 = 267`, more than `3^5 = 243`. With `q` threefold groups: `2·7^q + 13^q`. For `q = 1` this is `27`, the octahedron seen along the axis through two opposite triangles.

## Predictions

Filed on 2026-12-16 before any computer search for these groups. The statement above was found on paper; its proof is not on this page yet, and until then it counts as a prediction.

1. Two permutation groups `S_3 × S_3` around an axis: a search finds `267` and nothing below.
2. `S_3 × S_5` around an axis, which is not covered by the statement. On paper the least number is at least `2547` and at most `2787 = 2·7·31 + 13·181` (twisted prism over triangle × 4-simplex). Prediction: `2787`. This one is a guess: it says that a small middle block in one group and a large one in the other never save a face.

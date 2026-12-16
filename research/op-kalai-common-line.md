---
rg: 2
id: op-kalai-common-line
kind: claim
title: Kalai's bound 3^d for polytopes whose mirrors share a line, with several mirror groups around the line; what is missing over one cone is found over a neighbouring one
artifacts: [research/artifacts/op-convex/neighbour_check.py, research/artifacts/op-convex/slide_middle_block.svg]
---
**Statement.** Faces are nonempty and `P` is a face of itself. Let `P ⊂ R^d` be a convex polytope with interior points and `P = -P`. Let `W` be a finite reflection group that maps `P` to itself and whose fixed space is a line. Let `W_1, …, W_q` be its irreducible components, acting on `V_1, …, V_q`.

(a) `P` has at least `2·3^{d-1}` faces.

(b) `P` has at least `3^d` faces, except perhaps if `W` has four different components of the following kinds: one of type `A_n` with `n >= 5`; a second one of type `A_n` with `n >= 3` or `D_n` with odd `n`; and two more that do not contain `-1`.

(c) `P` has at least `3^d` faces also if all components without `-1` are of type `A_2` or `A_3`, except at most one, which is of type `A_n` with `n <= 6`.

So `P` has at least `3^d` faces if at most three components do not contain `-1`, and also if every component of type `A_n` has `n <= 4`. (The components without `-1` are those of type `A_n` with `n >= 2`, `D_n` with `n` odd, `E_6`, and `I_2(p)` with `p` odd.)

**An example.** Let the coordinates of `R^m` be divided into groups, and let `P = -P` be a polytope in the space of the vectors that have the same mean in each group, unchanged by all permutations inside each group. With at most three groups of any sizes, or with any number of groups of at most five coordinates each, `P` has at least `3^d` faces, `d` its dimension. With one group this is [[op-kalai-permutation-polytopes]].

**The principle.** Each face sits over one cone of the mirror arrangement. For permutations of `m` coordinates, a cone with two free directions is a division of the coordinates into three blocks: high, middle, low.

1. *If the middle block is the largest, there is always a face over the cone.* The nearest point of `P` and its normal have the same sign along the axis, by central symmetry. So the top and the bottom are separated, and only a face over the cone can connect them.
2. *If there are fewer than three such faces, the polytope shows the way to a neighbour.* Three faces are needed to come from the top to the bottom, unless somewhere the point `x` of `P` lies on one edge of the cone and its normal on the other. Then slide the middle block: some of its coordinates go up and the others down. The point stays in the same face until the moving coordinates join the high or the low block. This gives a face over a neighbouring cone, where the largest block is at the side (drawn on a square face of the 4-dimensional cube in `research/artifacts/op-convex/slide_middle_block.svg`).
3. *So a cone and its neighbours together always carry three faces.* Three is what the count needs: the `3^m` words in the letters high, middle, low with given block lengths come in threes, with the largest block high, in the middle, or low.

This is proved in the cases of (b) and (c). In general the proof gives two faces instead of three, hence (a). The two earlier classes, all permutations of the coordinates ([[op-kalai-permutation-polytopes]]) and one irreducible group around an axis ([[op-kalai-mirror-axis]] (b)), are the case `q = 1`; the proof here does not use them. If the mirrors have only the centre in common, step 1 alone is enough ([[op-kalai-mirror-polytopes]]).

**What is proved, cited, open.** Proved here, in [[op-kalai-common-line-proof]]: (a), (b) and (c). Cited there: Steinberg's theorem on stabilisers in reflection groups, and the classification of finite reflection groups. Open: `3^d` in the remaining case above, and polytopes whose mirrors have a plane or more in common, except those with at least `d - 4` pairwise perpendicular mirrors, which are settled in [[op-kalai-a-mirror-is-worth-a-dimension]].

**Evidence.** Exact face counts of random polytopes with the symmetry `S_{m_1} × … × S_{m_q}` around an axis, by `research/artifacts/op-convex/neighbour_check.py` (it counts the faces over every cone in integers; tested on cubes, cross-polytopes, slices of cubes and one twisted prism). "Violations" counts the cones with a large middle block that have no face, or fewer than three together with their neighbours (faces over cones with one more free direction count twice, as in the proof). This is evidence, not a proof.

| group | polytopes | violations | least number for a cone with its neighbours | least number of faces | `3^d` | three faces are |
|---|---|---|---|---|---|---|
| `S_4 × S_4` | 6594 | 0 | 3 | 2187 | 2187 | proved |

**Earlier results.** The bound `3^d` is known for `d <= 4` (Sanyal–Werner–Ziegler, https://arxiv.org/abs/0708.3661) and for `d` perpendicular mirrors (Chambers–Portnoy, https://arxiv.org/abs/2211.09215; Sanyal–Winter, https://arxiv.org/abs/2308.02909). For `d = 5` and all centrally symmetric polytopes there is a manuscript of October 2026 by K. Kitamura with a Lean proof (https://github.com/KitaKen1/kalai-three-pow-five); this is a claim that we have not checked, and nothing here uses it.

**More than `3^d`.** For many of these groups the exact least number of faces is in [[op-fewest-faces-around-an-axis]]: 267 for two threefold groups around an axis, where `3^d = 243`.

**Searched (2026-12-16):** the web and arXiv for the `3^d` conjecture with reflection groups, Coxeter groups and permutation groups, the list of OpenAI's public preprints (by title), and our own graph. We found no earlier answer for groups without `-1`. Two gaps: Zenodo has not been searched by itself, and a preprint of November 2026 with the title *Central hyperplane sections of Hanner polytopes and Kalai's 3^d conjecture* could not be opened.

## Attempts

1. **The remaining case.** Let `N` consist of the large middle divisions `(k,r,l)` in the components of a set `T`, and one ray in some other components. The proof needs three faces over `N` and its neighbours. It finds at least two. *Where it breaks* (Lemma 8 of the proof): suppose that there is one face `F` over `N` and one over one neighbour. Then `F` reaches from the top to the bottom, and this is possible only with help from two of the other components: near the top the point `x` has a part in the first and the normal `y` in the second, near the bottom it is the other way round. How much help a ray can give is measured by its reach `δ`; for the ray of `S_m` that divides the coordinates into `p` and `m - p` it is `|1 - 2p/m|`. If only one ray helps, or if `δ² < 1 - 2max(k,l)/m` for all of them, the comparison of top and bottom gives a contradiction. For two rays of larger reach the inequalities can all be satisfied, so a new idea is needed. The smallest case that is not covered is `S_3 × S_4 × S_5 × S_6` around an axis, `d = 15`. *What would revive it:* a proof that in the polytope without the other components (`P_T` in the proof) the point near the top or the bottom where `x` and `y` lie on different edges of the cone always gives two neighbours, not one. For `|T| = 1` this is Lemma 9.
2. **A bound by the central section alone.** Let `W_1` act on `V_1` and trivially on `U`, and let `Q = P ∩ U`. One could hope that `P` has at least `(1 + r_1)` times as many faces as `Q`, where `r_1` is the number of rays of the arrangement of `W_1`; then one could treat one component after the other. This is false, already for one mirror (`r_1 = 2`): let `Q` be a square, and replace one of its vertices by a short segment orthogonal to the plane, with this vertex as its midpoint. The convex hull has `5 + 9 + 6 + 1 = 21` faces, and `21 < 3·9`. A centrally symmetric example is in [[op-kalai-three-to-the-d-conjecture]], first attempt.

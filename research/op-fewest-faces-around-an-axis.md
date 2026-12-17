---
rg: 2
id: op-fewest-faces-around-an-axis
kind: claim
title: The least number of faces of a centrally symmetric polytope with several groups of mirrors around one axis; for two threefold axes it is 267, attained by a twisted prism
artifacts: [research/artifacts/op-convex/orbit_count.py, research/artifacts/op-convex/orbit_count_out.txt, research/artifacts/op-convex/above_middle_below.svg]
---
**Statement.** Faces are nonempty and a polytope is a face of itself. Let `W` be a finite reflection group on `R^d` whose fixed space is a line, with irreducible components `W_1, …, W_q` of the types `A_n`, `B_n`, `D_n` (`n >= 4`), `H_3`, `F_4`, `H_4`, `I_2(p)` (`p >= 3`). Let `P = -P` be a `W`-invariant convex polytope with interior points. Give each component two numbers:

| type of `W_i` | `A_i` (above the middle) | `B_i` (through the middle) |
|---|---|---|
| `A_n` | `(3^{n+1} - w(n+1))/2` | `w(n+1)` |
| `I_2(p)`, `p` odd | `2p + 1` | `4p + 1` |
| `B_n`, `D_n` | `3^n` | `3^n` |
| `I_2(p)`, `p` even; `H_3`; `F_4`; `H_4` | `2p+1`; 63; 241; 2641 | the same |

Here `w(2), w(3), … = 3, 13, 27, 141, 303, 1429, …` as in [[op-kalai-mirror-polytopes]] (c). So `A_i = 3, 7, 27, 51, 213, 379, …` for `A_1, A_2, A_3, …`; the two rows agree for `A_2 = I_2(3)`.

(a) Suppose that `W` is not one of the exceptions in [[op-kalai-common-line]] (b), or that `W` is one of the groups in (c) there. (At most three components without `-1` is enough.) Then `P` has at least

`2 A_1A_2…A_q + B_1B_2…B_q` faces.

(b) In the situation of (a) this number is attained, so it is the exact minimum, if no component is of type `A_n` with `n >= 4`; and also if exactly one is, and no component is of type `A_2` or `I_2(p)` with `p` odd.

(c) For the groups in (a), a polytope `P` with exactly `3^d` faces exists iff all components are of the types `A_n`, `B_n`, `D_n`, and at most one of them is of a type `A_n` with `n = 2` or `n >= 4`.

**The picture.** Put the axis upright. Cut a polytope at half height. Its faces are of three kinds: above the middle, through the middle, below it. For one group of mirrors the smallest numbers are `A_1`, `B_1`, `A_1`: the cube standing on a corner has `7 + 13 + 7 = 27`. For several groups each kind is multiplied by itself. So two threefold groups give `7·7 + 13·13 + 7·7 = 267`, and not `27·27/3 = 243`. Drawn in `research/artifacts/op-convex/above_middle_below.svg`.

**Attained by** the twisted prism: take a triangle times a triangle (dimension 4), put it at height `1`, its opposite at height `-1`, and take the convex hull. All its faces lie at the top, at the bottom, or go from the top to the bottom, so none is wasted. For polygons with an odd number `p` of sides it is the same. The other components in (b) enter as factors: a cube or a regular polytope.

**Examples.** `q` threefold groups around an axis: exactly `2·7^q + 13^q`, that is 27, 267, 2883, against `3^d = 27, 243, 2187`. A threefold and a fivefold one: `2·7·11 + 13·21 = 427`. The permutations of four coordinates and of any number `m` of others: exactly `3^d`, attained by the product of two cubes.

**What this says about Kalai's `3^d` conjecture** ([[op-kalai-three-to-the-d-conjecture]]). With mirrors around an axis the bound `3^d` is exact only if at most one of the groups needs the axis for itself. Two such groups cannot share it without further faces.

**What is proved, cited, open.** Proved here, in [[op-fewest-faces-around-an-axis-proof]]: (a), (b), (c). The lower bound uses the steps of [[op-kalai-common-line-proof]]. Open: the exact number if a component `A_n` with `n >= 4` meets a second group that needs the axis (see the predictions), components of type `E_n`, and the exceptions in (a).

**Searched (2026-12-16):** as for [[op-kalai-common-line]] and [[op-fewest-faces-with-given-mirrors]]; we found no earlier answer. For `d = 5` and all centrally symmetric polytopes there is a manuscript with a Lean proof of the bound `3^5` (K. Kitamura, https://github.com/KitaKen1/kalai-three-pow-five), which we have not checked. It would give 243 where the number here is 267.

## Predictions

Filed on 2026-12-16 in commit 4f15792ac, before any computer search for these groups and before the proof was written down.

1. Two permutation groups `S_3 × S_3` around an axis: a search finds `267` and nothing below. (Proved since: (a) and (b).)
2. `S_3 × S_5` around an axis. By (a) the least number is at least `2·7·51 + 13·141 = 2547`, and it is at most `2·7·31 + 13·181 = 2787`, by the twisted prism over triangle × 4-simplex. Prediction: `2787`. This is a guess: it says that a small middle block in one group and a large one in the other never save a face.

**Evidence.** Both predictions held. The search with `research/artifacts/op-convex/orbit_count.py` ran on 17 December ([output](artifacts/op-convex/orbit_count_out.txt)): for `S_3 × S_3` the smallest number among 346,666 polytopes is `267`, for `S_3 × S_5` it is `2787` among 92,136. Each search was ended by its limit of 240 seconds, so it does not show that nothing smaller exists; for `S_3 × S_5` only the bounds `2547` and `2787` are proved. The fresh reader recomputed the cases `A_2 × A_2` (267), `A_2 × A_3` (729) and `A_2 × A_4` (bound 2547) by hand.

## Attempts

1. **"Only one group can have the axis."** The first guess for the exact number was the product of a cube for one group and the best polytope without an axis for the others, for instance `27·13 = 351` for two threefold groups. This is wrong: the twisted prism has 267.
2. **A formula for all pairs `S_m × S_n`.** *Where it breaks:* for `m, n >= 5` three constructions are close to each other, and none is best everywhere. For `S_5 × S_5`: cube times slice `243·141 = 34263`; the two cubes glued along the axis, `{(u,v,s) : (u,s) in C, (v,s) in C}`, 34383; the twisted prism over two 4-simplices, `2·31² + 181² = 34683`. The lower bound is `2·51² + 141² = 25083`. *What would revive it:* a lower bound for the faces over a pair of cones, one with a small middle block and one with a large one.

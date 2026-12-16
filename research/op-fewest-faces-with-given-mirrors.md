---
rg: 2
id: op-fewest-faces-with-given-mirrors
kind: claim
title: The least number of faces of a polytope with given mirrors, for every irreducible finite reflection group; it is attained by the regular polytopes, the cube and Gosset's polytopes
artifacts: [research/artifacts/op-convex/fewest_faces.py, research/artifacts/op-convex/regular_bodies.svg]
---
**Statement.** Faces are nonempty and a polytope is a face of itself. Let `W` be a finite reflection group on `R^n` with fixed space `0`, and let `P` run through the `W`-invariant convex polytopes with interior points. Let `r` be the number of rays (one-dimensional cones) of the mirror arrangement of `W`.

(a) Every such `P` has at least `1 + r` faces. If `W` is irreducible, then equality holds iff `P` is a regular polytope and `W` is its whole symmetry group.

(b) For irreducible `W` the least number of faces is exactly the following.

| `W` | `1 + r` | least number of faces | attained by |
|---|---|---|---|
| `A_n` | `2^{n+1} - 1` | `2^{n+1} - 1` | simplex |
| `B_n`, `n >= 2` | `3^n` | `3^n` | cube |
| `I_2(p)`, `p >= 3` | `2p + 1` | `2p + 1` | regular `p`-gon |
| `H_3`, `F_4`, `H_4` | 63, 241, 2641 | 63, 241, 2641 | icosahedron, 24-cell, 600-cell |
| `D_n`, `n >= 4` | `3^n - n2^{n-1}` | `3^n` | cube |
| `E_6` | 1279 | 2791 | `2_21` |
| `E_7` | 17643 | 33771 | `3_21` |
| `E_8` | 881761 | 1503841 | `4_21` |

(c) If only the `P` with `P = -P` are admitted, then for irreducible `W` the least number is the one in (b), with three exceptions: for `A_n`, `n >= 2`, it is `w(n+1)`, the number of words in [[op-kalai-mirror-polytopes]] (c), attained by the section `Σ x_i = 0` of the cube `[-1,1]^{n+1}`; for `I_2(p)` with `p` odd it is `4p + 1`, attained by the regular `2p`-gon; for `E_6` it is `5869`, attained by the root polytope `1_22`.

(d) If `W` has the irreducible components `W_i`, with `r_i` rays, then `P` has at least `Π(1 + r_i)` faces. This is attained by some `P` iff every `W_i` is the symmetry group of a regular polytope.

**In one sentence.** Among all polytopes with the mirrors of a regular polytope, the regular one and its dual (and only regular ones) have the fewest faces.

**The picture.** The mirrors cut space into cones. Over every ray of this fan every invariant polytope has one face, so there are at least as many proper faces as rays. In a regular polytope there are no others: the rays are the axes through the centres of its faces (hexagon, cube and 24-cell are drawn in `research/artifacts/op-convex/regular_bodies.svg`). If the Coxeter diagram has a branch, then no polytope can do this. Suppose the faces over any two of the rays of one cone were nested. For three nodes in the three arms there would be `F(a) ⊂ F(b) ⊂ F(c)`. Seen from `b`, the arms of `a` and `c` are the same part of the diagram, and `F(b)` would have to be extended in the directions of this part (because of `a`) and not extended in them (because of `c`). So over one of the three pairs there are further faces. Counting the cheapest choice gives the numbers in the table, and Gosset's polytopes have just these.

**What this says about Kalai's `3^d` conjecture** ([[op-kalai-three-to-the-d-conjecture]]). For centrally symmetric polytopes with an irreducible group of mirrors of rank `d` the bound `3^d` is exact for `B_d`, `D_d` and `A_3 = D_3`. In all other cases of rank at least 2 the true minimum is larger: for example `63 > 27` for `H_3`, `241 > 81` for `F_4`, `2641 > 81` for `H_4`, `5869 > 729` for `E_6`, `33771 > 2187` for `E_7` and `1503841 > 6561` for `E_8`.

**Several groups around an axis.** If `P = -P` and the mirrors have a line in common, the exact least number for most groups is in [[op-fewest-faces-around-an-axis]].

**What is proved, cited, open.** Proved here: (a) to (d), in [[op-fewest-faces-with-given-mirrors-proof]]. Cited there: standard facts on finite reflection groups with their classification, and on the symmetry groups of regular polytopes; the case `A_n` of (c) and the bound in (d) are in [[op-kalai-mirror-polytopes]]. Open: the least number for reducible `W` with a component of type `D_n` or `E_n`; the least number in each single dimension of faces; and which polytopes attain it for `D_n` and `E_n`.

**Searched (2026-12-16):** our own graph, and the web for the least number of faces of polytopes invariant under a Coxeter or Weyl group, for lower bounds on face numbers under such symmetry, and for regular polytopes as minimisers. We found no earlier answer. Known are the face numbers of the polytopes in the table, the possible face vectors of 3-polytopes with a given symmetry group (https://arxiv.org/abs/2002.00355), and descriptions of the faces of the hull of one orbit.

**Evidence.** `research/artifacts/op-convex/fewest_faces.py` recomputes the numbers of rays, the least cost over all sets of pairs that meet the condition on the three arms, and the face numbers of the hull of the orbit of each fundamental weight, for `A_n` and `B_n` up to rank 8, `D_n` up to rank 10, and all exceptional groups. All numbers above agree.

## Attempts

1. **The count `1 + r` for all groups.** *Where it breaks:* for `D_n` and `E_n` it is never attained, because equality makes the group transitive on the complete flags.
2. **The same for reducible groups with components `D_n`, `E_n`.** *Where it breaks:* Lemma 3 of the proof compares the faces over rays of one component. With a second component present, the nearest point and the normal have further parts there, and the relation between two nodes depends on them.

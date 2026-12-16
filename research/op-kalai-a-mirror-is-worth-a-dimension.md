---
rg: 2
id: op-kalai-a-mirror-is-worth-a-dimension
kind: claim
title: In Kalai's 3^d conjecture a mirror is worth exactly one dimension; a smallest counterexample has no mirror and no centrally symmetric facet
artifacts: [research/artifacts/op-convex/two_ends_and_a_belt.svg]
---
**Statement.** Faces are nonempty, `P` is a face of itself, and `f(P)` is the number of faces. `P ⊂ R^d` is a convex polytope with interior points and `P = -P`. For a proper face `F` let `f(P/F)` be the number of proper faces of `P` that contain `F`, with `F` itself counted. "Kalai's bound in dimension `n`" means `f(Q) >= 3^n` for all centrally symmetric `n`-dimensional polytopes `Q`. A mirror of `P` is a hyperplane whose reflection maps `P` to itself; it contains 0, the centre of mass of `P`.

**1. Two ends and a belt.** Let `F` be a proper face that is centrally symmetric about a point `c`, and let `π` be the projection along the line `Rc`. Then

    f(P) >= 2·f(F)·f(P/F) + f(π(P)).

If instead the dual face of `F` in the polar body is centrally symmetric about `y`, then the same holds with the central section `P ∩ y^⊥` in place of `π(P)`. (`π(P)` and `P ∩ y^⊥` are centrally symmetric of dimension `d-1`. Points and segments are centrally symmetric, so every vertex, edge, facet and face of dimension `d-2` can be used.)

**2. A mirror is worth exactly one dimension.** For every `d >= 1` the following are equivalent:

- Kalai's bound in dimension `d-1`;
- Kalai's bound for all `P` of dimension `d` with a mirror;
- Kalai's bound for all `P` of dimension `d` with a centrally symmetric facet.

**3. What a smallest counterexample looks like.** If `f(P) < 3^d` and Kalai's bound holds in dimension `d-1`, then `P` has no mirror, no facet of `P` or of its polar body is centrally symmetric, every facet has fewer than `3^{d-1}` faces, every vertex lies in fewer than `3^{d-1}` proper faces, and `f(F)·f(P/F) < 3^{d-1}` for every proper face `F` that is centrally symmetric or has a centrally symmetric dual face.

**4. Without assumptions.** If `P` has at least `d-4` pairwise perpendicular mirrors, then `f(P) >= 3^d`.

**In dimension 5** the assumption of part 3 is a theorem. So a centrally symmetric 5-dimensional polytope has at least 243 faces as soon as it has one mirror, or one centrally symmetric facet, or one facet with at least 81 faces, or one 3-dimensional face with at least 12 edges.

**One dimension more, if the bound in dimension 5 is accepted.** For all centrally symmetric 5-dimensional polytopes there are manuscripts by K. Kitamura (https://github.com/KitaKen1/kalai-three-pow-five) and by P. Wu and Q. Peng (https://doi.org/10.5281/zenodo.25255614), which we have not checked. With them the proof of part 4 begins one dimension higher: `d - 5` pairwise perpendicular mirrors are enough, and in dimension 6 one mirror, or one centrally symmetric facet.

**The idea.** Look at the cube from above. Nine faces lie in the top, nine in the bottom, and nine reach from one to the other: the belt. The octahedron, standing on a vertex (`research/artifacts/op-convex/two_ends_and_a_belt.svg`), has nine faces at the upper vertex, nine at the lower one, and nine in the belt. In general, take a face `F` and its opposite `-F`. The faces that meet only `F` are at least `f(F)·f(P/F)` many. If `F` has a centre `c`, then the faces that one sees in the projection along `c` all lie in the belt: such a face that meets `F` in a point `x` contains also `x - 2c`, which is a point of `-F`. The belt is therefore at least as rich as a polytope of one dimension less. A mirror gives a face `F`, the highest one above the mirror, that is centrally symmetric together with its dual face; so each of the three parts has at least `3^{d-1}` faces if the bound is known in smaller dimensions.

**An example where it is exact.** Sanyal's polytope with the vertices `(±1,±1,0)` and `(±2,0,±1)` has 31 faces, and its section with the mirror `z = 0` is a hexagon with 13. It shows that a polytope can have fewer than three times as many faces as such a section. The highest face is an edge that lies in two facets, so part 1 gives `2·3·3 + 13 = 31`.

**Mirrors that share a plane.** Let `W` be a finite reflection group that maps `P` to itself, and let `U` be the common part of all its mirrors. Give each irreducible component a defect: `⌊n/2⌋` for `A_n`, 1 for `D_n` with `n` odd, 2 for `E_6`, 1 for `I_2(p)` with `p` odd, and 0 for all others, that is, for those that contain `-1`. If `dim U` plus the sum of the defects is at most 4, then `f(P) >= 3^d` by part 4. If `U` is a plane, this allows any number of components with `-1` together with one or two components of type `A_2`, `A_3`, `D_n` (`n` odd) or `I_2(p)` (`p` odd), or one of type `A_4`, `A_5` or `E_6`.

**Exactly `3^d` faces.** The same step from `d - 1` to `d` works for the question which bodies attain the bound: see [[op-kalai-equality-with-a-mirror]].

**What is proved, cited, open.** Proved here, in [[op-kalai-a-mirror-is-worth-a-dimension-proof]]: parts 1 to 4. Cited there: Kalai's bound for `d <= 4` (Sanyal–Werner–Ziegler, https://arxiv.org/abs/0708.3661, Theorem 1.1; with part 1 it has a proof by hand, [[op-kalai-up-to-dimension-four]]), used in part 4 and in dimension 5; and one fact on face lattices. Open: Kalai's conjecture itself ([[op-kalai-three-to-the-d-conjecture]]). By part 2 it is no easier for polytopes with a mirror than for all polytopes of one dimension less. The bounds for special groups in [[op-kalai-mirror-polytopes]], [[op-kalai-mirror-axis]] and [[op-kalai-common-line]] do not follow from this page: there the defect can be arbitrarily large.

**Earlier results, and what is added here.** The parts of the argument are known.

- For a facet in dimension 3 the inequality of part 1 is in Sanyal–Werner–Ziegler, beginning of Section 2. They remark that it is not enough from dimension 4 on, because all facets can have fewer than a third of the faces: their example is a slightly perturbed prism over an octahedron. So part 1 with a facet does not prove the conjecture, and the choice of `F` matters.
- For `d` perpendicular mirrors Sanyal and Winter (https://arxiv.org/abs/2308.02909, section "A combinatorial proof") sort the faces by the same three kinds, count the two ends as here, and find a central section in the belt. The bound for `d` perpendicular mirrors is also proved by Chambers–Portnoy, https://arxiv.org/abs/2211.09215.

Added here: for the belt one centre is enough, no mirror is needed; so part 1 holds for every vertex, edge and facet; and one mirror gives a face that is centrally symmetric together with its dual face, so that the induction needs only the mirrors one has. We found no earlier statement that one mirror or one centrally symmetric facet is enough. As the proof is short, it may well be known to experts.

**Searched (2026-12-16):** the three papers above for an induction, a smallest counterexample, or a single mirror; the slides of two talks by Winter on the same subject; the web with two searches; the list of OpenAI's public preprints (by title); our own graph.

## Attempts

1. **Other symmetries.** Let `g ≠ ±1` be a linear involution with `g(P) = P`, with eigenspaces of dimensions `a` and `b`, `a + b = d`. For `b = 1` this is a mirror. For `a, b >= 2` one would like to put `3^a` faces over each face `B` of the section `P ∩ E_-`. *Where it breaks:* the faces found over different `B` can coincide. This already happens for `a = 1`, and it must: the statement would give `f(P) >= 3·f(P ∩ H)` for a mirror `H`, and Sanyal's polytope with 31 faces has a section with 13. Taking only a vertex `B` gives a face `F` that is centrally symmetric, but its dual face need not be, and then the ends can be too small. This happens already for a half-turn in dimension 5 (`a = 3`, `b = 2`), where 81 faces are needed at an end: let `R` be the join of a segment and a parallelogram, a 4-dimensional polytope with `4·10 - 1 = 39` faces, with the involution that is the point reflection on both of them. The polar body of the convex hull of `R × {1}` and `-R × {-1}` has the half-turn, and a vertex `F` on the fixed plane with `f(F)·f(P/F) = 39`. *What would revive it:* a better lower bound for the belt when the ends are small, or a choice of 9 families for `b = 2`, eight around the polygon `P ∩ E_-` and one in the middle, that uses the shape of the polygon.
2. **A face `F` without a centre.** The count of the ends holds for every proper face. *Where it breaks:* for the belt, `F` or its dual face needs a centre. The first faces for which neither is automatic are the 2-dimensional faces of a 5-dimensional polytope.

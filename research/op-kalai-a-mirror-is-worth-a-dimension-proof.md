---
rg: 2
id: op-kalai-a-mirror-is-worth-a-dimension-proof
kind: route
title: Sort the faces by whether they meet a face F, its opposite, or both or neither; the projection along the centre of F lies in the third part
target: op-kalai-a-mirror-is-worth-a-dimension
requires: []
---
**Notation.** `P ⊂ R^d` is a polytope with interior points, `P = -P`, `d >= 1`, so 0 is an interior point. The polar body is `P° = {y : <y,x> <= 1 for all x in P}`. For a proper face `F` the dual face is `F* = {y in P° : <y,x> = 1 for all x in F}`. It is a proper face of `P°`, `dim F + dim F* = d-1`, and `G -> G*` is a bijection between the proper faces of `P` and of `P°` that reverses inclusion. So `f(P/F) = f(F*)`, and `f(P°) = f(P)`. For faces `F, G` let `F ∨ G` be the smallest face that contains both.

**Fact A.** *If `A ⊆ F ⊆ B` are faces of `P`, then there is a face `G` with `G ∩ F = A` and `G ∨ F = B`.* The faces between `A` and `B` form the face lattice of a polytope, and in the face lattice of a polytope every element has a complement (Sanyal–Winter, https://arxiv.org/abs/2308.02909, Lemma in the section "A combinatorial proof"; project along the face, which becomes a vertex, and take a facet of the image that does not contain this vertex). In the extreme cases `F = A` and `F = B` take `G = B` and `G = A`.

**Fact B.** *A proper face `B` never contains a point `x` together with `-x`,* since otherwise it would contain the interior point 0.

## Part 1

Let `F` be a proper face with `F = 2c - F`. Then `c` lies in `F`, so `c ≠ 0`. By Fact B, `F ∩ (-F)` is empty. Sort the faces `G` of `P` into three parts:

- *upper end:* `G` meets `F` but not `-F`;
- *lower end:* `G` meets `-F` but not `F`;
- *belt:* `G` meets both or neither.

The map `G -> -G` exchanges the two ends. So `f(P)` is twice the number of faces in the upper end plus the number in the belt.

**The upper end has at least `f(F)·f(P/F)` faces** (Sanyal–Winter, same section; this holds for every proper face `F`). Take a face `A` of `F` and a proper face `B` of `P` that contains `F`. There are `f(F)·f(P/F)` such pairs. Let `G` be as in Fact A. Different pairs have different `G`, since `A = G ∩ F` and `B = G ∨ F`. As `A` is not empty, `G` meets `F`. If `G` contained a point `x` of `-F`, then `x` would lie in `B`, and `-x`, a point of `F`, also, against Fact B. So `G` is in the upper end.

**The belt has at least `f(π(P))` faces.** For a face `K` of `π(P)` the set `G = P ∩ π^{-1}(K)` is a face of `P`, and different `K` give different `G`. If `K = π(P)`, then `G = P` meets both `F` and `-F`. Otherwise there is `y ≠ 0` with `<y,c> = 0` such that `G` consists of the points of `P` where `<y,·>` has its largest value `h`. Suppose that `G` contains a point `x` of `F`. Then `2c - x` is in `F`, so `x - 2c` is in `-F`, and `<y, x-2c> = <y,x> = h`. So `x - 2c` is in `G`, and `G` meets `-F`. In the same way, with `-c` in place of `c`, if `G` meets `-F`, then it meets `F`. So `G` is in the belt.

Together this is the inequality. The body `π(P)` is a centrally symmetric polytope of dimension `d-1`, since `c ≠ 0`.

**The polar version.** Let `F*` be centrally symmetric about `y`. Apply what is proved to `P°` and its proper face `F*`. The number of proper faces of `P°` that contain `F*` is the number of faces of `F`. The projection of `P°` along `y`, seen in `y^⊥`, is the polar body of the section `P ∩ y^⊥`, so it has as many faces as this section. This gives `f(P) >= 2·f(P/F)·f(F) + f(P ∩ y^⊥)`.

If `F` is a facet, then `F*` is a vertex `y`, and the inequality `f(P) >= 2·f(F) + f(P ∩ y^⊥)` can be seen directly: the faces of `F`, the faces of `-F` and the faces of `P` that meet the parallel hyperplane through 0 are three disjoint families, and the third has at least `f(P ∩ y^⊥)` members, since a face `K` of the section is `G ∩ y^⊥` for the smallest face `G` of `P` that contains `K`.

## A sufficient condition

**(S)** *Let Kalai's bound hold in dimension `d-1`. Let `F` be a proper face such that `F` or `F*` is centrally symmetric and `f(F)·f(P/F) >= 3^{d-1}`. Then `f(P) >= 3^d`.* This is part 1, since `π(P)` or `P ∩ y^⊥` has at least `3^{d-1}` faces.

**Lower dimensions.** If `Q` is a polytope of dimension `n`, then the prism `Q × [-1,1]` has `3·f(Q)` faces: `K × {-1}`, `K × [-1,1]` and `K × {1}` for the faces `K` of `Q`. So Kalai's bound in dimension `n+1` implies it in dimension `n`, and "in dimension `d-1`" includes all smaller dimensions.

## The face above a mirror

A reflection that maps `P` to itself fixes the centre of mass of `P`, which is 0. So its mirror contains 0.

**Lemma.** *Let the reflection `s` in the hyperplane `e^⊥`, `|e| = 1`, map `P` to itself. Let `t` be the largest value of `<e,x>` on `P`, and `F = {x in P : <e,x> = t}`. Then `F` is centrally symmetric about `te`, `F*` is centrally symmetric about `e/t`, and the projection along `e` maps `P` onto `P ∩ e^⊥`. The linear spans `L` and `L*` of the differences of points of `F` and of `F*` are orthogonal to each other and to `e`, and `L + L* = e^⊥`.*

*Proof.* As 0 is an interior point, `t > 0`. The map `-s` sends `P` to itself, fixes `e` and is `-1` on `e^⊥`. So it maps `F` to itself, and on the hyperplane `<e,x> = t` it is the point reflection at `te`. So `F` is centrally symmetric about `te`, and `te` is in `F`. The map `-s` is orthogonal, so it maps `P°` and `F*` to themselves. Every `y` in `F*` satisfies `<y,te> = 1`, so `F*` lies in the hyperplane `<e,y> = 1/t`, and there `-s` is the point reflection at `e/t`. For `x` in `P` the point `(x + s(x))/2` is in `P` and is the projection of `x` to `e^⊥`. Finally `L ⊥ e` and `L* ⊥ e` by what was said, and for `x` in `F` and `y` in `F*` we have `<y - e/t, x - te> = 1 - 1 - 1 + 1 = 0`. The dimensions of `L` and `L*` have the sum `d-1`. ∎

## Part 2

Let Kalai's bound hold in dimension `d-1`, hence in all smaller dimensions.

*If `P` has a mirror,* take `F` from the Lemma, `k = dim F`. Then `f(F) >= 3^k` and `f(P/F) = f(F*) >= 3^{d-1-k}`. By (S), `f(P) >= 3^d`.

*If `P` has a centrally symmetric facet `F`,* then `f(F) >= 3^{d-1}` and `f(P/F) = 1`. By (S), `f(P) >= 3^d`.

Conversely, let `Q` be a centrally symmetric polytope of dimension `d-1`. The prism `Q × [-1,1]` has a mirror and the centrally symmetric facet `Q × {1}`, and it has `3·f(Q)` faces. If it has at least `3^d` faces, then `f(Q) >= 3^{d-1}`. ∎

## Part 3

This is part 2, applied to `P` and to `P°` (which has as many faces as `P`), and (S). For a facet `F` the dual face is a point and `f(P/F) = 1`; for a vertex `F` we have `f(F) = 1`. ∎

*Dimension 5.* Kalai's bound holds in dimension 4 (Sanyal–Werner–Ziegler). If `F` is a face of dimension 3, then `F*` is a segment and `f(P/F) = 3`. By Euler's formula a 3-dimensional polytope with `e` edges has `2e + 3` faces, itself included. So `e >= 12` gives `f(F)·f(P/F) >= 27·3 = 81`.

## Part 4

By induction on `d` we prove: *if `P` has `m` pairwise perpendicular mirrors and `d - m <= 4`, then `f(P) >= 3^d`.* For `d <= 4` this is the theorem of Sanyal, Werner and Ziegler (for `d = 0`, `P` is a point and `f(P) = 1`). Let `d >= 5`. Then `m >= 1`. Let `e_1, …, e_m` be unit vectors orthogonal to the mirrors and `s_1, …, s_m` the reflections. Take `F`, `F*`, `L`, `L*` from the Lemma for `e = e_1`.

Let `j >= 2`. As `e_j ⊥ e_1`, the reflection `s_j` fixes `e_1`. So it maps `F` and `F*` to themselves, fixes their centres, and maps `L` and `L*` to themselves. Write `e_j = u + v` with `u` in `L` and `v` in `L*`. From `s_j(e_j) = -e_j` we get `s_j(u) = -u` and `s_j(v) = -v`, so `u` and `v` are multiples of `e_j`. As they are orthogonal, one of them is 0. So `e_j` lies in `L` or in `L*`.

Let `p` of the vectors `e_2, …, e_m` lie in `L` and `q` in `L*`, `p + q = m - 1`. Let `k = dim L`. Then `F`, moved so that its centre is 0, is a centrally symmetric polytope with interior points in `L`, with `p` pairwise perpendicular mirrors, and `F*` is one in `L*` with `q` such mirrors. The numbers `k - p` and `(d-1-k) - q` are not negative, and their sum is `d - m <= 4`. So both are at most 4, and by induction `f(F) >= 3^k` and `f(P/F) = f(F*) >= 3^{d-1-k}`. The projection of `P` along `e_1` is `P ∩ e_1^⊥`. It has dimension `d-1` and the mirrors of `s_2, …, s_m`, and `(d-1) - (m-1) <= 4`, so by induction it has at least `3^{d-1}` faces. By part 1, `f(P) >= 2·3^{d-1} + 3^{d-1} = 3^d`. ∎

**The defects.** An irreducible reflection group of rank `n` contains at least `n - δ` pairwise perpendicular mirrors, with the defect `δ` as in the claim. For `A_n` take the vectors `e_1 - e_2, e_3 - e_4, …`, which are `⌊(n+1)/2⌋ = n - ⌊n/2⌋` many. For `D_n` take `e_1 ± e_2, e_3 ± e_4, …`, which are `2⌊n/2⌋` many. `E_6` contains `D_4`, which gives four. `I_2(p)` has one mirror, and two perpendicular ones if `p` is even. The remaining groups `A_1`, `B_n`, `D_n` (`n` even), `E_7`, `E_8`, `F_4`, `H_3`, `H_4` contain `-1` (Humphreys, *Reflection groups and Coxeter groups*, Section 3.7: all exponents are odd). A reflection group of rank `n >= 1` that contains `-1`, irreducible or not, contains `n` pairwise perpendicular mirrors: for a mirror `e^⊥` the elements of the group that fix `e` form a group generated by reflections (Steinberg), which acts on `e^⊥` and contains `-s_e`, that is, `-1` on `e^⊥`; so one goes on by induction, down to rank 0. The mirrors of different components are perpendicular. So a group `W` whose mirrors have the space `U` in common has at least `d - dim U - (sum of the defects)` pairwise perpendicular mirrors.

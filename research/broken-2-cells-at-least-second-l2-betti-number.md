---
rg: 2
id: broken-2-cells-at-least-second-l2-betti-number
kind: claim
title: To make the Cayley complex of a group look like a tree one must break at least b_2^(2) of its 2-cells per group element, and for triangle-free right-angled Artin groups exactly that many
distinct_from:
  one-relator-groups-sofic: that is Son's theorem, whose method breaks almost no 2-cells; this says how many must be broken for any presentation, and so for which groups the method cannot work.
  kazhdan-groups-have-positive-tree-defect: that shows that the number is positive for infinite Kazhdan groups, also when b_2^(2) is zero; this is the lower bound by b_2^(2).
---

**The picture.** Take the Cayley complex of a group: vertices, edges for the generators, a 2-cell for every relator at every vertex. Every edge may be *rerouted*: replaced by
another path with the same two ends. Try to do this so that the boundary of a 2-cell, after rerouting, runs back along itself and cancels completely, as every closed
path in a tree does. A 2-cell for which this fails is *broken*. How many 2-cells per vertex must be broken?

**Definition.** Let `P = <S | R>` be a finite presentation of a group `G`, and `q : F(S) -> G` the quotient map. A *rerouting* consists of a free probability-measure-preserving action of `G`
on a standard space `(X, mu)` and a Borel cocycle `a : F(S) x X -> F(S)`, so `a(uv, x) = a(u, vx) a(v, x)`, with `q(a(u, x)) = q(u)`. So the edge from `x` to `sx` is replaced
by the path that starts at `x` and reads the word `a(s, x)`. The 2-cell of `r` at `x` is broken if `a(r, x)` is not `1` in the free group. The *tree defect* `td(P)` is the
infimum, over all reroutings, of

    sum over r in R of mu{ x : a(r, x) is not 1 }.

This is the quantity that Son makes small (*Soficity of One-Relator Groups and Reducible Presentations*, arXiv:2610.02213v3, Section 3).

**Theorem 1.** `td(P) >= b_2^(2)(G)` for every finite presentation `P` of `G`.

**Theorem 2.** Let `L` be a finite graph without triangles, `A_L` its right-angled Artin group and `P_L` the standard presentation. Then `td(P_L) = b_1(L) = b_2^(2)(A_L)`. For example, for the product
of free groups of ranks `m, n >= 1` the tree defect is `(m-1)(n-1)`: of the `mn` commuting squares at each vertex, `m+n-1` can be saved.

**Proposition 3 (defect zero).**
1. Whether `td(P) = 0` depends only on `G`. If so, `G` is sofic (Son, Proposition 3.2).
2. There is a rerouting without broken 2-cells if and only if `G` is treeable.
3. If `G` is approximately treeable, then `td(P) = 0`. This includes amenable groups, and groups with an approximately treeable normal subgroup and amenable quotient.
4. If `G` has a finite reducible presentation without proper powers, or one relator, then `td(P) = 0` (Son, Proposition 8.1 and Section 7).

Groups with defect zero are closed under extensions by amenable groups on both sides: see `amenable-kernels-keep-tree-defect-zero`.

**What it means.**
- `F_2 x F_2` is residually finite, so sofic, and still one of its four squares must be broken. So a small defect is a reason to be sofic, not the only one.
- Let `G` be infinite with property (T) and a finite 2-dimensional `K(G,1)`. Then `b_2^(2)(G) = 1 + b_2(G)`, so at least one 2-cell per vertex is broken.
- The gap between the cost of `G` and `1 + b_1^(2)(G) - b_0^(2)(G)` can be added on the right side of Theorem 1: see `few-broken-2-cells-make-a-group-cheap`.
- The number depends on the presentation: if the squares of the four commutators are added as relators for `F_2 x F_2`, it is 2. For presentations with aspherical presentation complex we know no
  example where the bound is not sharp. See `tree-defect-equals-second-l2-betti-in-dimension-two`.

**What is known and what is added.** Approximately (or almost) treeable groups were introduced by R. Lyons; that their `b_n^(2)` vanish for `n >= 2` is due to Gaboriau
(arXiv:math/0405458, Theorem 0.8). Amenable extensions: Goldbring--Seward--Tucker-Drob, arXiv:2507.03195, Lemma 7.2. Statements 1 and 4 are Son's. Added here: the count of broken 2-cells as
an invariant of the presentation, the lower bound for each presentation, and the exact values. We found no earlier source for these (searches of 2026-12-16, not exhaustive). Defect zero does not imply
approximately treeable: see `defect-zero-does-not-imply-approximately-treeable`.

**Status.** Proved in `broken-2-cells-at-least-second-l2-betti-number-proof`.

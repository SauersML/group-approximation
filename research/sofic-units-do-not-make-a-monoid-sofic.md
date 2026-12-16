---
rg: 2
id: sofic-units-do-not-make-a-monoid-sofic
kind: claim
title: A finitely generated monoid whose group of units is residually finite, and whose non-units form one orbit of right-zero elements, need not be sofic
distinct_from:
  soficity-of-monoids-depends-on-nonunit-products: there the failure comes from products of non-units, with a right action of the units that also occurs in a sofic monoid, and only Kun's theorem of 2016 is used; here it comes from the right action alone.
  kun-thom-nonsofic-wreath: that is about groups; this is about monoids with a residually finite group of units.
  commuting-sofic-actions-need-not-combine: that is about actions on sets by permutations; here a transitive set is made into a monoid and acts by maps that are far from injective.
---
**Definition** (Ceccherini-Silberstein and Coornaert; Kambites). A monoid `M` is *sofic* if for every finite `K ⊆ M` and `ε > 0` there are a nonempty finite set `Y` and maps `f_m : Y -> Y`, `m ∈ M`, with `f_1 = id`, such that `f_g(f_h(y)) = f_{gh}(y)` for at least `(1 − ε)|Y|` points `y`, for `g, h ∈ K`, and `f_g(y) = f_h(y)` for at most `ε|Y|` points, for
`g ≠ h` in `K`. This is left soficity. `M` is right sofic if the opposite monoid is sofic.

This is Kambites' form. Ceccherini-Silberstein and Coornaert (Definitions 3.1 and 3.2) ask only that `f_1(y) = y` for at least `(1 − ε)|Y|` points `y`. Both forms define the same monoids: take a model in their sense for `K` and `ε/3`, and replace `f_1` by the identity. If `g = 1` or `h = 1`, then `f_g(f_h(y)) = f_{gh}(y)` now holds for all `y`. Otherwise `f_g` and `f_h` are unchanged and only `f_{gh}` may have changed, on at most `ε|Y|/3` points. For `g ≠ h`, at most one of `f_g`, `f_h` has changed.

**Statement.** Let `Γ < G` be a pair of Kun and Thom (`kun-thom-nonsofic-wreath`, Theorem E), and let `X = Γ\G` be the set of right cosets `Γg`, on which `G` acts from the right. Let `M = G ⊔ X` with the product of `G` and

    x·g = xg,    g·x = x,    x·y = y      (g ∈ G, x, y ∈ X).

Then `M` is a finitely generated monoid with the following properties.
1. The `J`-class of the identity is `G`. It is the group of units, and it is residually finite.
2. `M` is not sofic.
3. `M` is right sofic.
4. For every orbit of the right translation action of `G` on `M`, the quotient of `G` by the pointwise stabilizer of the orbit is residually finite. For `q = 2` these stabilizers are trivial.

**The questions it answers.** M. Kambites, *A large class of sofic monoids*, arXiv:1401.7248v1, p. 11 (Semigroup Forum 91 (2015), 282–294).
- Question 5.3: "Let M be a monoid in which the J-class of the identity is a sofic group. Is M necessarily sofic?" No.
- Question 5.2: "Let M be a monoid in which the J-class of the identity is a sofic group G, and such that quotients of G by orbit stabilisers under the right translation action on M are all sofic. Is M necessarily sofic?" No, by item 4. (In that paper the quotients are by pointwise stabilizers of orbits.) Kambites proves soficity when these quotients are amenable; the example shows that "amenable" cannot be replaced by "residually finite".

T. Ceccherini-Silberstein and M. Coornaert, *On sofic monoids*, arXiv:1304.4919v5, p. 22, on left and right soficity: "We don't know, however, whether or not these two notions also coincide for general monoids." They do not, by items 2 and 3.

**How hard the answers are.** They are short. A reader who knows the pair of Kun and Thom, and their remark that the action of `G` on `G/Γ` is not sofic, can write down the answer to Question 5.3 in about ten lines: define `M` as above; in a sofic model on `Y`, most points `s` of `Y` give a map `x ↦ f_x(s)` that is injective on a given finite part of `X` and satisfies `f_x(f_g(s)) = f_{xg}(s)`, so the action of `G` on `X` would be sofic. This is the second proof in the route. Question 5.2 needs in addition that the largest normal subgroup of `G` inside `Γ` is finite, a matrix computation of a few lines (item 4). Right soficity, and with it the difference between left and right soficity, is an explicit finite model, also about ten lines (item 3). All the depth is in the theorem of Kun and Thom. This page adds only the monoid. Question 5.3 alone has a still shorter answer from any finitely generated group `Q` that is not sofic: map a free group `F` onto `Q` by `π`, and take `F ⊔ Q` with `g·q = π(g)q`, `q·g = qπ(g)` and the products of `F` and `Q`. The units are free and the monoid is not sofic; the proof is in `soficity-of-monoids-depends-on-nonunit-products`, under "How hard the answer is". This does not answer Question 5.2, because the quotient of `F` for the orbit `Q` is `Q` itself.

**Trust.** Item 2 rests on Kun and Thom, arXiv:2608.06222v3, Theorems E and 4.1, an unrefereed preprint of 2026. The other items are elementary.

**In Lean 4 since 16 December 2026**, for `q = 2`, `r = d = 3`, with no hypothesis and only the axioms propext, Classical.choice and Quot.sound (commit 5c346f091). `GroupApproximation/SurjunctiveNonsofic/NonsoficMonoid.lean` contains
- items 1, 2 and 4: `exists_fg_not_isSoficMonoid`;
- the answers to Questions 5.3 and 5.2: `not_forall_isSoficMonoid` and `not_forall_isSoficMonoid_of_orbitStabiliser`;
- items 2 and 3 together: `exists_fg_isSoficMonoid_op_not_isSoficMonoid`, and `exists_fg_rightSofic_not_leftSofic` with the definition of Ceccherini-Silberstein and Coornaert. That the two definitions agree is `isSoficMonoid_iff_hamming`.

The nonsofic action of Kun and Thom is proved there too, so in this case nothing rests on an unrefereed text. Not in Lean: other values of `q`, `r`, `d`. The statements were compared with the printed questions by a second AI agent; no human expert has read them.

**What it does not say.** Question 5.4 of the same paper, whether soficity depends only on the units and their right translation action, is not answered by this example: here the failure comes from the right action alone. The answer is no, by another example, see `soficity-of-monoids-depends-on-nonunit-products`. That example also answers Questions 5.2 and 5.3, without the theorem of Kun and Thom. The monoid `M` is far from cancellative; a nonsofic group is a cancellative nonsofic monoid, so
the remark in arXiv:1304.4919 that such an example would be interesting is answered by the nonsofic groups themselves.

---
rg: 2
id: finitely-generated-torsion-group-in-monod-shalom-class
kind: claim
title: "Every non-elementary hyperbolic group has an infinite torsion quotient with non-zero second bounded cohomology in its regular representation; so the class of Monod and Shalom contains finitely generated groups that are not acylindrically hyperbolic"
distinct_from:
  monod-shalom-group-without-loxodromics: "that page gives countable groups that are not finitely generated, made by infinite towers of amalgams; here the groups are finitely generated torsion groups, made as limits of quotients of hyperbolic groups"
  torsion-group-with-large-second-bounded-cohomology: "that page is about trivial real coefficients and second homology; here the coefficients are the regular representation, and bounded cocycles with values in any dual Banach module are pushed to the quotient"
---

A countable group `G` is in the *class of Monod and Shalom*, `C_reg`, if `H_b^2(G; l^2(G)) ≠ 0`. This is second bounded cohomology with coefficients in the regular representation. All countable acylindrically hyperbolic groups are in `C_reg` (Hamenstädt; Hull and Osin, [arXiv:1203.5436](https://arxiv.org/abs/1203.5436)). A group is *acylindrically hyperbolic* if it acts on a hyperbolic space by isometries, acylindrically and not elementarily. Such a group contains elements of infinite order.

**Theorem 1 (bounded 2-cocycles pass to deep fillings).** Let `H` be a non-elementary hyperbolic group and `t` an element of infinite order. There are numbers `C` and `m_0` such that the following is true for all large multiples `m` of `m_0`. Let `H̄ = H/⟨⟨t^m⟩⟩`, let `V` be a dual Banach module of `H̄`, and let `c: H^3 → V` be a bounded alternating homogeneous cocycle of `H`. Then `H̄` has a bounded alternating homogeneous cocycle `c̄: H̄^3 → V` with

- `‖c̄‖ <= (1 + C/m)‖c‖`;
- `|c̄(x̄, ȳ, z̄) - c(x, y, z)| <= (C(x, y, z)/m)‖c‖` for all `x, y, z` in `H`, where `C(x, y, z)` does not depend on `m`, `V` and `c`;
- on `H`, the pull-back of `c̄` and `c` differ by the coboundary of a cochain, which need not be bounded.

**Theorem 2.** Let `Γ` be a non-elementary hyperbolic group. Then `Γ` has an infinite quotient `G` in which every element has finite order, and which is in `C_reg`.

*Consequence.* There is a finitely generated group in `C_reg` that is not acylindrically hyperbolic. No element of `G` is loxodromic for any isometric action on a hyperbolic space.

*Addition.* For some `Γ`, for example for the free product of `n >= 2` cyclic groups of large order, `G` can be chosen such that its first `l^2`-Betti number is positive. Then `G` is also in the class `D_reg` of Thom (non-amenable groups with an unbounded quasi-cocycle into `l^2(G)`).

Route: `finitely-generated-torsion-group-in-monod-shalom-class-pf`.

## The printed question

I. Belegradek asks in *Topology of open nonpositively curved manifolds*, [arXiv:1306.1256](https://arxiv.org/abs/1306.1256) (version 3, Question 8.2), whether every group in `C_reg` is acylindrically hyperbolic. The class is defined there for countable groups. The page `monod-shalom-group-without-loxodromics` answers this with groups that are not finitely generated, and leaves open whether there are finitely generated ones. Theorem 2 gives them.

*A printed answer without an example.* E. Breuillard, M. Kalantar, M. Kennedy and N. Ozawa write in [arXiv:1410.2518](https://arxiv.org/abs/1410.2518) (version 3, after Theorem 6.5) that the classes `C_reg` and `D_reg` "both properly contain the class of acylindrically hyperbolic groups". For `C_reg` this is a negative answer to Belegradek's question. They give no example, proof or reference for the word "properly". For `D_reg` the torsion groups of Osin are examples. For `C_reg` we found no example in the literature.

A. Minasyan and D. Osin ([arXiv:1310.6289](https://arxiv.org/abs/1310.6289), Section 2.4) discuss the known examples. They mention the finitely generated infinite torsion groups with positive first `l^2`-Betti number of Osin and of Lück and Osin. These are in `D_reg`. Whether they are in `C_reg` is not said. Osin's groups are limits of the same kind of sequence as ours. By the addition above, his construction gives groups in `C_reg`, too, if the orders of the elements grow fast enough. For the residually finite groups of Lück and Osin we do not know it.

**What stays open.** Minasyan and Osin ask whether "in `C_reg`", "in `D_reg`" and "acylindrically hyperbolic" are equivalent for *finitely presented* groups. Our groups are limits of infinitely many quotients, and we do not expect them to be finitely presented. So Theorem 2 says nothing about this question. We also do not know whether `G` in Theorem 2 can always be chosen in `D_reg`, for example if `Γ` has property (T).

## The reason in short

In `H̄` the axis of a conjugate of `t` has become a circle of length `m`. A path that follows a part of this circle could also take the other way around. For three points one has to decide this for each of the three paths, and the decisions must fit together, in an equivariant way. In general there is no equivariant choice without defects (see the remark on exact extension). So we choose at random: cut each circle at a random point, and never cross the cut. For three points the decisions then fit together at every circle, unless the three paths branch at the circle and the cut falls into a short piece at the branching. There are at most six such pieces, of bounded length. So the probability of a defect is at most `const/m`, and a defect costs only a bounded number of triangles.

The map from cocycles to cocycles is linear and does not raise the norm by more than the factor `1 + C/m`. The product of such factors can be kept below 2 in an infinite sequence of steps. So a cocycle survives when one element after the other gets finite order. To see that the class in the limit is not zero, we carry along a sequence of finite tests. The `k`-th test shows that the cocycle is not the coboundary of a cochain of norm at most `k`. It involves only finitely many elements, so it is not disturbed by later steps with large `m`.

## Remarks

- *Property (T).* If `Γ` has property (T), then so has `G`. Then the first `l^2`-Betti number of `G` is zero. So such a `G` is not one of the examples of Osin and of Lück and Osin.
- *Trivial coefficients.* For `V = R` Theorem 1 gives again, with another constant, Theorem 1 of `torsion-group-with-large-second-bounded-cohomology`: the Gromov norm on `H_2` goes down at most by the factor `1 + C/m` in a deep filling.
- *No exact extension.* In Theorem 1 the factor `1 + C/m` cannot be replaced by a number below `1/(1 - 1/m)`. Let `H` be the fundamental group of a closed surface of genus 2, `α` its fundamental class, and `t` the class of a curve that cuts the surface into two tori with one hole. The norm of `α` is 4. In `H̄` the image `ᾱ` is a sum of the classes of two tori with one cone point of order `m`, so its norm is at most `4 - 4/m`. Let `c` be a real cocycle of norm 1 for which `⟨c, α⟩` is close to 4. By the third property `⟨c̄, ᾱ⟩ = ⟨c, α⟩`. So `‖c̄‖` is at least about `4/(4 - 4/m)`.
- *What the proof needs.* The proof of Theorem 1 uses only the projections to the axes and that `E(t)` is amenable. We expect that it works for all hyperbolically embedded infinite virtually cyclic subgroups. We have not written this down.

## Status

Proved here on paper. An AI system wrote the proof. One independent AI reader went through all steps and found no wrong step and no gap. The reader asked for small repairs, which were made. The addition on the first `l^2`-Betti number was suggested by this reader and written after the reading, so nobody has checked it independently. No human expert has read the pages, and nothing is formalized. We use two facts from the literature: the projections to the cosets of a hyperbolically embedded subgroup (Dahmani, Guirardel and Osin, arXiv:1111.7048; Bestvina, Bromberg, Fujiwara and Sisto, arXiv:1711.08722), and that deep fillings of hyperbolic groups are hyperbolic. We read these papers in the parts that we use.

Searched on 2026-12-16. Web: finitely generated torsion groups with non-zero second bounded cohomology in the regular representation; extension of bounded cocycles to Dehn fillings of hyperbolic groups. arXiv (abstracts): bounded cohomology together with the regular representation, acylindrically hyperbolic groups, Dehn fillings, rotating families, hyperbolically embedded subgroups, torsion groups, Tarski monsters; quasi-cocycles together with torsion, Burnside groups and the regular representation. Zenodo: the same subjects. We found no earlier finitely generated example, and no earlier form of Theorem 1 with a bound for the norm. We did not go through all papers that cite the sources. The nearest results that we know: R. Frigerio, M. B. Pozzetti and A. Sisto (arXiv:1311.7633) extend quasi-cocycles from a hyperbolically embedded subgroup to the group; B. Tao (arXiv:2511.21306) extends quasimorphisms from the kernel of a filling to the group; K. Fujiwara and J. F. Manning (arXiv:1012.1039) and N. Petrosyan and B. Sun (arXiv:1908.01290) compare simplicial volumes under fillings.

---
rg: 2
id: monod-shalom-group-without-loxodromics
kind: claim
title: "A countable torsion-free simple group with non-zero second bounded cohomology in its regular representation in which no element is loxodromic for any isometric action on a hyperbolic space; the free Q-group of rank 2 is another example; so the class of Monod and Shalom is larger than the class of acylindrically hyperbolic groups"
---

A countable group `G` is in the *class of Monod and Shalom*, `C_reg`, if `H^2_b(G; ℓ^2(G)) ≠ 0`. This is bounded cohomology with coefficients in the regular representation. The class was introduced as a cohomological form of negative curvature.

A group is *acylindrically hyperbolic* if it has a non-elementary acylindrical action by isometries on a hyperbolic space. Every countable acylindrically hyperbolic group is in `C_reg` (U. Hamenstädt; M. Hull and D. Osin; M. Bestvina, K. Bromberg and K. Fujiwara).

**Theorem 1 (cocycles extend over trees).** Let a group `G` act on a tree. Let `v` be a vertex, let `A` be its stabilizer, and suppose that the stabilizer in `A` of every edge at `v` is amenable. Let `V` be a dual Banach `G`-module and let `n ≥ 2`. Then every bounded alternating homogeneous cocycle `A^{n+1} → V` of the group `A` is the restriction of a bounded alternating homogeneous cocycle `G^{n+1} → V` of the group `G`, with the same supremum norm.

The restriction is exact, not only up to a coboundary. So one can apply the theorem infinitely often, without any loss.

**Theorem 2.** (a) There is a countable torsion-free group `G` in `C_reg` in which all non-trivial elements are conjugate. In particular `G` is simple, and no element of `G` is loxodromic for any isometric action of `G` on a hyperbolic space.

(b) The free `Q`-group of rank 2 is in `C_reg`. This is the `Q`-completion, in the sense of G. Baumslag, of the free group of rank 2. It is countable and torsion-free, every element has exactly one `n`-th root for every `n ≥ 1`, and every finitely generated subgroup that is not cyclic is acylindrically hyperbolic.

*Neither of these groups is acylindrically hyperbolic.*

Route: `monod-shalom-group-without-loxodromics-pf`.

## The printed question

I. Belegradek, *Topology of open nonpositively curved manifolds*, arXiv:1306.1256v3, Question 8.2 (page 16). The class is defined there for countable groups. The question is:

> Is every group in `C_reg` acylindrically hyperbolic?

By Theorem 2 the answer is no.

**A sentence in print that says this already, without an example.** E. Breuillard, M. Kalantar, M. Kennedy and N. Ozawa, *C\*-simplicity and the unique trace property for discrete groups*, arXiv:1410.2518v3, p. 22, write: "The classes `C_reg` and `D_reg` both properly contain the class of acylindrically hyperbolic groups". They give no example and no reference for the word "properly". For `D_reg` it is known, by the torsion groups named below. For `C_reg` we found no source: Minasyan and Osin (arXiv:1310.6289, p. 7) know examples only in the union of the two classes. So the inclusion may have been known to experts; what we can offer is an example with a proof.

**What stays open.** Our groups are not finitely generated. Finitely generated examples are on a later page, `finitely-generated-torsion-group-in-monod-shalom-class`: every non-elementary hyperbolic group has an infinite torsion quotient in `C_reg`. Open is the question for finitely presented groups.

- *Finitely presented groups.* A. Minasyan and D. Osin (arXiv:1310.6289) ask whether the conditions "in `C_reg`", "in `D_reg`" and "acylindrically hyperbolic" are equivalent for a finitely presented group. They "do not really believe in a positive answer to this question in full generality". Theorem 2 says nothing about this.
- *Finitely generated groups (answered on the later page).* Osin, and W. Lück and Osin, constructed finitely generated infinite torsion groups with positive first `ℓ^2`-Betti number. They are not acylindrically hyperbolic, and they are in the class `D_reg` of A. Thom (non-amenable groups with an unbounded quasi-cocycle into `ℓ^2(G)`). An honest cocycle is a quasi-cocycle, but it gives the class zero in `H^2_b`. So this does not show that these groups are in `C_reg`. Thom proved that a group in `D_reg` is in `C_reg` or has positive first `ℓ^2`-Betti number; whether one of the two classes contains the other was not known to Osin in 2017 (arXiv:1501.03066, Section 3). The later page gives finitely generated groups in `C_reg` that are not acylindrically hyperbolic, by another method.
- *Why trees do not give one directly.* If a finitely generated group is the union of an increasing sequence of subgroups, it is equal to one of them. So the towers used here cannot end in a finitely generated group.

## Remarks

**The reason in short.** `C_reg` survives infinite towers of amalgams and HNN extensions over amenable groups. Acylindrical hyperbolicity does not. In (a) every `g` becomes conjugate to `g^2`, so its translation length is 0. In (b) every element gets roots of all orders, but a loxodromic element of an acylindrical action has only finitely many roots.

**What is known about the ingredients.** The core of the proof of Theorem 1 is due to M. Bucher, M. Burger, R. Frigerio, A. Iozzi, C. Pagliantini and M. B. Pozzetti (arXiv:1305.2612): the projection to the star of a vertex, the sum over the vertices, and the fact that at most one term is not zero. They treat trivial real coefficients and finite graphs of countable groups with amenable edge groups. What we add are dual modules, arbitrary trees with a condition only at `v`, and an elementary averaging. We did not find this in print, but it will not surprise experts. They also point out that in degree 2 such a map need not send coboundaries to coboundaries. Theorem 1 speaks about cocycles only, and nothing more is used. For free products this goes back to P. Rolli, *Quasi-morphisms on free groups*, arXiv:0911.4234: bounded odd functions on the factors, summed along the normal form, give non-trivial classes in `H^2_b` with real coefficients (Proposition 4.2), and Bucher et al. explain in a remark how Rolli's map is related to theirs. Rolli also describes the same construction for free groups with coefficients in a Hilbert space (Section 2, Remark (iii)), and writes there that it seems to be unknown whether `H^2_b` of a free group is non-zero for non-trivial unitary representations. (For the regular representation it was known, see Step 3 of the route.) The formalized variant named under Status follows this idea; Step 3 of our proof on paper uses paths in the Cayley tree, in the manner of R. Brooks, instead. The description of free `Q`-groups by adding roots one after the other goes back to Baumslag. O. Kharlampovich and A. Myasnikov showed that the stages can be taken hyperbolic (*Hyperbolic groups and free constructions*, arXiv:math/9605205, Theorem 8). F. Fournier-Facio (arXiv:2507.14009) showed that the second bounded cohomology of non-abelian free `Q`-groups with trivial real coefficients has infinite dimension. The group in (a) is the classical construction of G. Higman, B. H. Neumann and H. Neumann.

**Both classes.** The groups in Theorem 2 have first `ℓ^2`-Betti number 1, so they are in `D_reg` too. Indeed, let `N(G)` be the von Neumann algebra of the union `G`. The edge groups, and in (b) also the new vertex groups `<r>`, are infinite cyclic, so their homology with coefficients in `N(G)` has dimension 0. By the Mayer--Vietoris sequence the kernel and the cokernel of `H_1(A_i; N(G)) → H_1(A_{i+1}; N(G))` have dimension 0. Homology commutes with the union, and the modules of dimension 0 are closed under submodules, quotients, extensions and direct limits. So the kernel and the cokernel of `H_1(A_0; N(G)) → H_1(G; N(G))` have dimension 0 too. The free group `A_0` of rank 2 has first `ℓ^2`-Betti number 1, and so has `G`.

**More generally.** The proof shows this: if `A` is a countable torsion-free group in `C_reg`, then `A` is a subgroup of a countable torsion-free group in `C_reg` in which all non-trivial elements are conjugate.

## Status

Proved here on paper. An AI system wrote the proof. One independent AI reader went through all steps, found no mathematical error in the proofs, and asked for small repairs; the same reader read the repaired text. Three points were suggested by this reader, who is not an independent reader of them: that the group in (b) is the free `Q`-group, the argument with the maximal virtually cyclic subgroup at the end of the proof, and the first `ℓ^2`-Betti number. No human expert has read the pages.

**Formalized in part.** The answer to Belegradek's question is formalized in Lean 4: `GroupApproximation.MonodShalom.negativeAnswer` in `GroupApproximation/MonodShalom/Main.lean`, for real and complex coefficients, with no theorem assumed. It is compiled, and it uses only the three standard axioms of Lean. The group there is another one: it contains the free product `C * Z` with `C` of order three, and every element has finite order or is conjugate to its square. So it is not torsion-free. An AI agent compared the formal statement with the printed question and found it faithful; a hyperbolic space is a geodesic space there, as in Osin's papers. Theorem 1 is formalized only for 2-cocycles with values in a Hilbert space, for HNN extensions with cyclic edge groups. Theorem 2, that is, the torsion-free simple group and the free `Q`-group, is not formalized.

**What we read.** We read the papers with an arXiv number that are quoted here only in the parts that we use. The papers of Hamenstädt; Hull and Osin; Bestvina, Bromberg and Fujiwara; Monod and Shalom; Mineyev, Monod and Shalom; Bestvina and Feighn; Baumslag; Higman, Neumann and Neumann; and those of Osin and of Lück and Osin on torsion groups are cited from other sources. Of these only the theorem of Bestvina and Feighn is used in the proof, for (b).

Searched on 2026-12-16 (web search): the class of Monod and Shalom together with groups that are not acylindrically hyperbolic; infinite torsion groups with unbounded quasi-cocycles in the regular representation; bounded cohomology of amalgams over amenable groups with coefficients in dual modules; divisible groups and bounded cohomology in the regular representation; the question of Minasyan and Osin. We found no earlier answer to Belegradek's question. We did not go through all papers that cite the sources.

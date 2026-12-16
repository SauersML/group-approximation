---
rg: 2
id: aspherical-manifold-bounding-no-hadamard-quotient
kind: claim
title: "For every n >= 4 some closed aspherical smooth n-manifold is not a boundary component of any manifold whose interior has a complete Riemannian metric of nonpositive sectional curvature"
distinct_from:
  closed-aspherical-manifold-no-hadamard-actions: that is about isometric actions of the fundamental group; here the manifold itself is excluded as a boundary, also of manifolds in which its group dies
  smooth-cat-minus-one-n-manifolds-not-riemannian: there the group of a closed manifold is not a subgroup of the group of a complete manifold of nonpositive curvature; here maps that are not injective on groups are excluded as well
---

**Statement.** For every `n >= 4` there is a closed aspherical smooth `n`-manifold `P` such that the following holds. If `W` is a connected smooth manifold with boundary, compact or not, and a connected component of the boundary of `W` is diffeomorphic to `P`, then the interior of `W` has no complete Riemannian metric of sectional curvature `K <= 0`.

Route: `aspherical-manifold-bounding-no-hadamard-quotient-pf`.

**The questions.** I. Belegradek and T. T. Nguyen Phan, *Non-aspherical ends and nonpositive curvature*, arXiv:1212.3303, say that `B` *bounds* `N` if `B` and `N` are connected, not necessarily compact, manifolds and `B` is diffeomorphic to the boundary of `N`. They consider closed manifolds `B` with the property

> (i) bounds no manifold whose interior has a complete metric of `K <= 0`

They construct closed manifolds with this property that are not aspherical, and write in the introduction (page 3 of the arXiv version 2):

> By contrast, one does not know whether a closed *aspherical* manifold `B` can satisfy (i). A basic difficulty is that `B x (0,1)` could admit a complete metric of `K <= 0`.

The manifolds `P` satisfy (i). I. Belegradek, *Topology of open nonpositively curved manifolds*, arXiv:1306.1256, asks in the section on non-aspherical ends (Question 17.1, page 31 of the arXiv version 3):

> Does every closed aspherical manifold bounds a manifold whose interior admits a finite volume complete metric of `K <= 0`?

The answer is no in every dimension `>= 4`, also without the condition on the volume. The wordings are those of the arXiv versions.

**What is new and what is not.** The way from the group to the manifold is essentially in arXiv:1212.3303: a group is called *anti-NP_n* there if it has no nontrivial homomorphism to the group of a complete `n`-manifold of `K <= 0`, and the proof of Theorem 3.1 there (by our count in the source) uses this property to exclude boundaries. It applies Theorem 2.7, which is stated for the stronger property that there is no nontrivial homomorphism to the group of any aspherical `n`-manifold, and which leaves out the case that `B` bounds a contractible manifold. Step 4 of the proof here excludes that case. What was missing is a closed *aspherical* manifold whose group has it. This is provided by `closed-aspherical-n-manifold-generated-by-copies`. For `n >= 6` the earlier theorem
`closed-aspherical-manifold-generated-by-copies` is enough.

**Low dimensions.** Closed aspherical manifolds `B` of dimension 1 and 2 have metrics of `K <= 0`, so they do not satisfy (i): `B` bounds `B x [0,1)`. This says nothing about finite volume. We do not treat dimension 3.

**Status** (2026-12-16): read in full by one AI referee, "correct"; two points were read by a second AI referee, "correct". The referee did not write the text, but proposed a part of the argument: the first version used the homology of `P`, and the referee noticed that the group is enough, and proposed Step 4 and the choice of `G`. For these two points the first referee is not independent. The second referee, who had no part in the proof, read only these two points and asked for one change of wording, which is made. The AI agent pal-scout, who had found a weaker form of this corollary on its own, also read Steps 2 to 4 and found no error. In dimensions 4 and 5 the result depends on `closed-aspherical-n-manifold-generated-by-copies`, which two independent AI referees have read, both "correct". No human expert has reviewed it, and it is not formalized.

**Searched** on 2026-12-16: this graph, and the web by two searches (closed aspherical manifolds that do not bound manifolds with a complete metric of nonpositive curvature on the interior; cusp cross-sections of finite volume manifolds of nonpositive curvature). Obstructions are known for ends of manifolds of finite volume with a lower bound on the curvature: K. Fujiwara and T. Shioya, *Graph manifolds as ends of negatively curved Riemannian manifolds*, Geom. Topol. 24 (2020), 2035--2074, quote for `-1 <= K < 0` that the simplicial volume (Gromov), the l^2-Betti numbers and the Euler characteristic (Belegradek) of an end vanish. The statement here has no condition on the volume and no lower bound. We found no earlier answer to the two questions. The AI agent pal-scout went through the papers that cite the two sources: Semantic Scholar lists 3 for arXiv:1212.3303 and 9 for arXiv:1306.1256. By their titles, and for all but one also by a search in the text, none answers either question. MathSciNet was not searched, and we have not seen the printed version of the survey.

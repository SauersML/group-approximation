---
rg: 2
id: smooth-cat-minus-one-4-manifold-not-riemannian
kind: claim
title: "Some smooth closed 4-manifold has a locally CAT(-1) metric and the 3-sphere as boundary at infinity, but no Riemannian metric of nonpositive curvature (a question of Davis, Januszkiewicz and Lafont)"
distinct_from:
  two-complex-cat-minus-one-closed-4-manifold-retract: that is the construction of the 4-manifold; this shows that some of these manifolds have no Riemannian metric of nonpositive curvature
  closed-negatively-curved-manifold-group-not-rf: that asks for a Riemannian metric together with a group that is not residually finite; this shows that a locally CAT(-1) metric cannot always be replaced by a Riemannian one
---

There is a closed smooth 4-manifold `P` with the following properties.

1. `P` has a piecewise hyperbolic metric of curvature `<= -1`, so it is locally CAT(-1), and `pi_1(P)` is word-hyperbolic.
2. The universal cover of `P` is homeomorphic to `R^4`, and its boundary at infinity is homeomorphic to `S^3`.
3. `P` has no Riemannian metric of nonpositive sectional curvature. More strongly, `pi_1(P)` is not a subgroup of the fundamental group of any
   complete Riemannian manifold of nonpositive sectional curvature, of any dimension. So no manifold homotopy equivalent to `P` has a
   complete metric of this kind either.

Route: `smooth-cat-minus-one-4-manifold-not-riemannian-proof`.

**Why a subgroup is enough.** We do not claim that the whole group `pi_1(P)` has the fixed point property. Only the subgroup `H = pi_1(K)` has it: whenever `H` acts by isometries on a Hadamard manifold (complete, simply connected, of nonpositive curvature), some point is fixed by all of `H`. Suppose that `P` had a Riemannian metric of nonpositive curvature. It is complete, since `P` is closed, so the universal cover `Y` with this metric is a Hadamard manifold. `pi_1(P)` acts on `Y` by deck transformations. These are isometries, and none of them except the identity fixes a point. This is true for the elements of `H` in particular. But `H` has a fixed point in `Y`. So `H` would be trivial, and it is not, because the universal cover of `K` is unbounded. Nothing else about the position of `H` in `pi_1(P)` is used, only that `pi_1(K) -> pi_1(P)` is injective. This holds because `P` retracts onto its copy of `K`.

**And strict hyperbolization?** For suitable pieces, the groups that strict hyperbolization gives for closed manifolds act properly and cocompactly on CAT(0) cube complexes, and a subgroup of finite index lies in some `SL_m(Z)` (J.-F. Lafont and L. Ruffoni, arXiv:2206.03620, Theorem 1.2). Such a group contains no infinite subgroup `H` with the fixed point property. Suppose it did. The property passes to subgroups `H_0` of finite index, because an action of `H_0` on `Y` induces one of `H` on the product of `[H : H_0]` copies of `Y`, which is again a Hadamard manifold; a point of the product that is fixed by `H` has a coordinate that is fixed by `H_0`. Take for `H_0` the intersection of `H` with the subgroup of finite index. So an infinite subgroup of `SL_m(Z)` would fix a point of the Hadamard manifold `SL_m(R)/SO(m)`. But the stabilizers of points in `SL_m(Z)` are finite. So the argument above says nothing about those manifolds, and `P` is not one of them: a hyperbolic group that acts properly and cocompactly on a CAT(0) cube complex has a subgroup of finite index in some `SL_m(Z)` (Agol; Haglund and Wise), so `pi_1(P)` does not act in this way on any CAT(0) cube complex. This is why another construction is needed. It is no contradiction if the whole group `pi_1(P)` acts on some Hadamard manifold without a fixed point; the argument needs a fixed point for `H` only.

**A second path that is closed.** One may hope for easier examples in which every link is an orthogonal join of circles and a round sphere, as for branched coverings along totally geodesic submanifolds that cross at right angles. There are none among the complexes of hyperbolic polytopes, if one asks, as in the claim above, that no smooth structure on the manifold has a Riemannian metric of nonpositive curvature: such a manifold always has some smooth structure with a Riemannian metric of negative curvature (`orthogonal-cone-angles-smooth-to-riemannian`). That theorem says nothing about the other smooth structures.

**Easier input** (2026-12-16). The complex of triangles used in the proof can be replaced by the explicit one in `explicit-triangle-complex-with-fixed-points`. Then Weil's bound for a character sum is not needed; everything else stays.

**The question.** M. Davis, T. Januszkiewicz and J.-F. Lafont, *4-dimensional locally CAT(0)-manifolds with no Riemannian smoothings*, Duke Math. J. 161 (2012),
1--28, arXiv:1002.4235, end with: "Can one construct examples of smooth, locally CAT(-1)-manifolds `M^n` with the property that `d^infty M~` is homeomorphic to
`S^(n-1)`, but which do not support any Riemannian metric of nonpositive sectional curvature?" B. Sathaye repeats it in arXiv:1707.03433. Their own obstruction
needs flats, which a CAT(-1) space does not have. This claim answers the question with yes, in dimension 4. No Sandhu--Thom complex is used.

**Two readings, and a short answer in dimension 4 from other work** (2026-12-16). The question does not say whether the smooth structure is fixed.

- *Up to homeomorphism.* In Section 2 of the paper a manifold `M` "supports a Riemannian smoothing provided one can find a smooth Riemannian manifold (N, g), with g a Riemannian metric of nonpositive sectional curvature, and a homeomorphism f : N -> M". In this sense no smooth structure on `M` may have such a metric.
- *For the given smooth structure.* Then there is a short answer in dimension 4. Let `X` be a closed hyperbolic 4-manifold and `S` one of the exotic 4-spheres of OpenAI's preprint *Exotic four-spheres detected by Khovanov homology* of 4 December 2026, Theorem 1.1. By A. Verjovsky, arXiv:2612.09805 (6 December 2026), Corollary 25, conditional on that theorem, `X # S` has no Riemannian metric of nonpositive sectional curvature. It is homeomorphic to `X`, so it carries a locally CAT(-1) metric and has the 3-sphere at infinity. This last step is ours; Verjovsky speaks neither of CAT(-1) metrics nor of this question.

The claim above answers the question in both readings, and it says more: the obstruction lies in the fundamental group (item 3). `X # S` does not have this property, since its group is that of a hyperbolic manifold.

**Dimensions.** In dimension at most 3 there is no such closed manifold: by geometrization a closed aspherical 3-manifold with hyperbolic group is hyperbolic.
For `n >= 5` closed locally CAT(-1) manifolds that are not homotopy equivalent to a closed Riemannian manifold of negative curvature were known, from the hyperbolization of
Davis and Januszkiewicz (1991) and its strict form by Charney and Davis (1995); see Section 2 of the paper of 2012. In some of them the boundary at infinity is not a sphere. For `n = 4k >= 8` there are
some with a sphere at infinity, but they are not homotopy equivalent to any closed smooth manifold (A. Bartels, W. Lueck and S. Weinberger, *On hyperbolic groups with spheres as boundary*, arXiv:0911.3725, Example 5.2).
*Smooth* closed examples with a sphere at infinity for every `n >= 4` are in `smooth-cat-minus-one-n-manifolds-not-riemannian`, by another construction.

**Credit.** That a group with a fixed point on every Hadamard manifold, embedded in the group of a closed aspherical manifold by Davis' reflection group trick, gives a
closed aspherical manifold without a complete metric of nonpositive curvature is in I. Belegradek, *Topology of open nonpositively curved manifolds*,
arXiv:1306.1256, Section "Homotopy obstructions (after Gromov and Izeki--Nayatani)". With one of Gromov's hyperbolic groups and the hyperbolic reflection group trick of Avramidi, Okun and Schreve
(`hyperbolic-reflection-group-trick`) the closed manifold can even have a hyperbolic group. What is added here is the locally CAT(-1) metric on the closed manifold, from
`two-complex-cat-minus-one-closed-4-manifold-retract`, and an explicit locally CAT(-1) complex to start from. A closed 4-manifold with hyperbolic group that is not
homotopy equivalent to any PL 4-manifold, so to no smooth 4-manifold, was known (J.-F. Lafont and L. Ruffoni, arXiv:2206.03620, Corollary 1.6, after Davis and Januszkiewicz); the question asks for smooth manifolds.

**Can it be put together from known results?** We asked this on 2026-12-16, for a reader who knows Izeki and Nayatani, Belegradek's survey and the hyperbolization theorems. Half of it, yes.

- *The obstruction takes less than a page.* A group of type F with a fixed point on every Hadamard manifold, and a reflection group trick, give a closed aspherical manifold without a complete metric of nonpositive curvature. This is
  Belegradek's remark, quoted under Credit.
- *The locally CAT(-1) metric on the closed manifold we could not get this way.* One needs a closed locally CAT(-1) manifold whose group contains the given fixed point group. The relative construction of B. Hu, described in Section 2 of
  R. Charney and M. Davis, *Strict hyperbolization*, Topology 34 (1995), keeps a given complex as a totally geodesic subcomplex and a retract, but its metric is piecewise Euclidean of curvature `<= 0`. Their strict step replaces the cubes and so changes the group, and they
  write that they understand a relative version only in Hu's case.
- *Strict hyperbolization of closed manifolds cannot help, for a reason.* With suitable pieces its groups are virtually compact special (J.-F. Lafont and L. Ruffoni, arXiv:2206.03620), so they have a finite-index subgroup that embeds in some `SL_N(Z)`. An infinite torsion-free
  subgroup of such a group has a finite-index subgroup that acts on the Hadamard manifold `SL_N(R)/SO(N)` without a fixed point, and the fixed point property passes to subgroups of finite index. So no infinite torsion-free group with the fixed point property lies in it.
- The reflection group trick of Avramidi, Okun and Schreve gives a hyperbolic group, not a CAT(-1) metric. The relative strict version (J.-F. Lafont and L. Ruffoni, *Relative cubulation of relative strict hyperbolization*, arXiv:2304.14946, with an appendix by D. Groves and J. Manning) and the pieces of M. Bustamante, E. Reyes and S. Riolo, arXiv:2604.05956, do not contain such a statement either.

So the new part is the metric, that is `two-complex-cat-minus-one-closed-4-manifold-retract`. Its proof takes several pages. It uses links without empty squares after P. Przytycki and J. Swiatkowski. This is our reading of the papers named here; no expert has confirmed it.

**Searched** on 2026-12-16: this graph, the web, arXiv and Zenodo by web search, and texts that mention the paper of 2012. We found no earlier answer. The short answer for the given smooth structure, above under "Two readings", was found later the same day.

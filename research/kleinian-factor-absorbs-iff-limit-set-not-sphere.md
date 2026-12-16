---
rg: 2
id: kleinian-factor-absorbs-iff-limit-set-not-sphere
kind: claim
title: For a torsion-free nonelementary convex cocompact Kleinian group G, L(G) = L(G * Z) holds exactly when the limit set is not the whole sphere
distinct_from:
  surface-group-factors-are-free-group-factors: that identifies the factors of Fuchsian groups; this treats Kleinian groups, including one-ended ones that do not split over a cyclic group, and shows absorption, not that the factor is a free group factor.
  hyperbolic-3-manifold-absorbs-iff-infinite-volume: that is the general form, with cusps allowed; this is the case without cusps, with a shorter proof and in any dimension.
  first-l2-betti-positive-iff-free-absorption: that is the open general question; this answers it for one natural class.
---

**Theorem.** Let `G` be a torsion-free, nonelementary, convex cocompact discrete
group of orientation preserving isometries of hyperbolic 3-space, with limit set
`Lambda`.

- If `Lambda` is not the whole sphere, then `L(G) = L(G * F_n)` for all
  `1 <= n <= infinity`. The isomorphism can be chosen as close to the inclusion as one
  likes on any finite subset of `G`.
- If `Lambda` is the whole sphere, that is, if `G` is a cocompact lattice, then `L(G)`
  and `L(G * Z)` are not isomorphic.

In the language of 3-manifolds: let `N` be a compact orientable irreducible
3-manifold whose fundamental group is infinite, not cyclic, and contains no `Z^2`. Then
`L(pi_1 N)` absorbs a free copy of `L(Z)` exactly when `N` has a boundary. Reason: a
sphere in the boundary would make `N` a ball and a torus in the boundary would give
`Z^2` or make `N` a solid torus, so all boundary components have genus at least 2. By
Thurston (hyperbolization of the pared manifold with empty parabolic locus) or, if
`N` is closed, by Perelman, `pi_1 N` is a group as in the theorem. The limit set is the
sphere exactly if `N` is closed: compare cohomological dimension 3 with at most 2.

**Why it is of interest.** If `N` is a compact hyperbolic manifold with nonempty totally
geodesic boundary, `pi_1 N` is one-ended and does not split over a cyclic group (its
limit set is a Sierpinski carpet; Bowditch). Still its von Neumann algebra is that of
its free product with any free group. For Schottky groups the theorem is the known
isomorphism of the free group factors.

**What each direction rests on.** Neither direction uses the theorem that all free
group factors are isomorphic.

- *Not the sphere, so absorption:* a construction. Outside inputs are Sullivan's and
  Ahlfors' theorems on limit sets and the strong Atiyah conjecture for 3-manifold
  groups (Kielak-Linton). Random matrices and soficity play no role.
- *The sphere, so no absorption:* an invariant, free entropy dimension in the form of
  strong 1-boundedness (Jung, Hayes, Shlyakhtenko). It counts matrix models, so it uses
  that lattices are residually finite. Coarser invariants do not see the difference: `G` and
  `G * Z` are both ICC hyperbolic groups, so both factors are strongly solid (Chifan-Sinclair),
  hence prime and without Cartan subalgebra, and neither has property (T).

**Any dimension.** The first part holds for every torsion-free nonelementary convex
cocompact discrete group `G` of isometries of `H^n` with critical exponent
`delta(G) < 2` that satisfies the strong Atiyah conjecture over `Q`.

**Convex cocompactness matters.** The fibre group of a closed hyperbolic 3-manifold
that fibres over the circle is a surface group whose limit set is the whole sphere,
and its factor does absorb.

**With cusps** the right condition is infinite volume:
`hyperbolic-3-manifold-absorbs-iff-infinite-volume`. For all 3-manifold groups it is negative Euler
characteristic: `three-manifold-factor-absorbs-iff-euler-negative`.

**Open.** Whether these `L(G)` are free group factors. This is known for free groups and
torsion-free Fuchsian groups (arXiv:2609.11074).

---
rg: 2
id: sofic-action-permanence-in-three-families-proof
kind: route
title: Clique separators and fibering give membership; Euler characteristic and the middle-dimensional Betti numbers of lattices exclude the rest
target: sofic-action-permanence-in-three-families
requires:
  - sofic-action-permanence-stops-at-higher-l2-betti
  - virtually-rfrs-cd2-coherence-characterization
---

Items 1, 2, 3 below refer to `sofic-action-permanence-stops-at-higher-l2-betti` where this is said; otherwise to the present claim. `b_k` are L2-Betti numbers.

## Item 1

**(a) implies (b).** Induction on the number of vertices. If `D` is complete, `A(D)` is free abelian, hence amenable. If `D` is chordal and not complete, it is the union of two proper induced subgraphs `D_1`, `D_2` whose intersection `K` is complete, possibly empty, with no edges between `D_1 - K` and `D_2 - K` (Dirac, *On rigid circuit graphs*, 1961). Induced subgraphs of chordal graphs are chordal. `A(D)` is the amalgam of `A(D_1)` and `A(D_2)` over the free abelian group `A(K)`. So it is in `S_0`.

**(b) implies (a).** If `D` is not chordal, it has an induced cycle `C_n`, `n >= 4`, and `A(C_n)` is a subgroup of `A(D)`. For `n >= 4` the graph `C_n` has no triangle, so the Salvetti complex of `A(C_n)` is a two-dimensional classifying space with one vertex, `n` edges and `n` squares. The Euler characteristic is `1 - n + n = 1`. It equals `b_0 - b_1 + b_2`, and `b_0 = 0` because the group is infinite. So `b_2 >= 1`. By item 3 of the general claim, `A(D)` is not in `S_0`.

**(a) and (c)** are equivalent by Droms, *Graph groups, coherence, and three-manifolds*, J. Algebra 106 (1987), 484-489, Theorem 1.

## Item 2

(a), (c) and (d) are equivalent by `virtually-rfrs-cd2-coherence-characterization`, for the field `Q`.

**(d) implies (b).** A free-by-cyclic group is an extension of a free group, which is treeable, with cyclic quotient. `G` is measure equivalent to its subgroups of finite index.

**(b) implies (a)** by item 3 of the general claim.

## Item 3

`S_0` is closed under measure equivalence, and all lattices in `L` are measure equivalent. So either all lattices in `L` are in `S_0` or none is. Passing to the quotient of `L` by its finite center changes a lattice only by a finite normal subgroup, which is a measure equivalence. So only the Lie algebra matters. The noncompact simple Lie algebras of real rank one are those of `SO(n,1)`, `n >= 2`, `SU(n,1)`, `n >= 2`, `Sp(n,1)`, `n >= 2`, and `F_4(-20)`.

- `SO(2,1)`, locally `SL(2,R)`: some lattices are virtually free, and free groups are treeable.
- `SO(3,1)`, locally `SL(2,C)`: the group of the figure-eight knot is a lattice in `PSL(2,C)`, and its complement fibers over the circle with fiber a once-punctured torus (Thurston). So this lattice is an extension of `F_2` with quotient `Z`.
- *Equal rank.* Let `L` have a compact Cartan subgroup and let `m` be half the dimension of its symmetric space `Y`. By Borel, *The L2-cohomology of negatively curved Riemannian symmetric spaces*, Ann. Acad. Sci. Fenn. 10 (1985), Theorem A, `Y` has nonzero square integrable harmonic forms in degree `m`; they form a sum of discrete series representations. `L` has a cocompact lattice (Borel 1963), and it can be taken torsion-free after passing to the quotient by the center (Selberg). For such a lattice `b_m` is the von Neumann dimension of the space of these forms (Dodziuk, Topology 16 (1977), 157-165), and this is positive if the space is not `0`. Measure equivalent groups have proportional Betti numbers (Gaboriau 2002, Theoreme 6.3), so `b_m` is positive for every lattice in `L`. The degree `m` is `n/2` for `SO(n,1)` with `n` even, `n` for `SU(n,1)`, `2n` for `Sp(n,1)` and `8` for `F_4(-20)`. It is at least `2` in all cases other than `SO(2,1)`. So these lattices are not in `S_0`, by item 3 of the general claim.
- `SO(n,1)` with `n >= 5` odd: the integer points of `SO(n,1)`, for the standard form, are a lattice that contains the integer points of `SO(n-1,1)`, a lattice there with nonzero Betti number in degree `(n-1)/2 >= 2`. So it is not in `S_0`, and no lattice in `SO(n,1)` is.

## Item 4

`A(C_n)` is a subgroup of `A(D)`, and `S` is closed under subgroups (Alpeev, https://arxiv.org/abs/1706.01864, Theorem 5.2). This is the first sentence. If every `A(C_n)`, `n >= 4`, has a nonsofic action, then so has `A(D)` for every nonchordal `D`, and for chordal `D` the group `A(D)` is in `S_0` by item 1, and `S_0` is contained in `S` (item 1 of the general claim). Conversely, the graphs `C_n`, `n >= 4`, are not chordal. ∎

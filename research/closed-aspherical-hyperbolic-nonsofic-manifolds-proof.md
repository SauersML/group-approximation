---
rg: 2
id: closed-aspherical-hyperbolic-nonsofic-manifolds-proof
kind: route
title: Thicken the two-dimensional classifying space to a compact manifold and close it up by the hyperbolic reflection group trick
target: closed-aspherical-hyperbolic-nonsofic-manifolds
requires:
  - torsion-free-nonsofic-hyperbolic-group
  - direct-finiteness-fails-in-every-positive-char
  - hyperbolic-reflection-group-trick
  - elek-szabo-sofic-permanence
---

**Step 1. Thickening.** Let `G` be a group with a finite connected two-dimensional classifying space `K`, and let `n >= 4`.
Then there is a compact aspherical PL `n`-manifold `N` with nonempty boundary and `pi_1(N) = G`.

Collapsing a maximal tree of the 1-skeleton, we may assume that `K` has one vertex. So `K` is, up to homotopy, the complex of
a finite presentation of `G`. Take a 4-ball and attach one orientable 1-handle for each generator. The boundary of the
result is a connected sum of copies of `S^1 x S^2` (or `S^3`), and its fundamental group is the free group on the
generators. In a 3-manifold every finite family of free homotopy classes of loops is represented by disjoint embedded
circles. Attach 2-handles along such circles for the relators, with any framings. The resulting compact 4-manifold `W`
is homotopy equivalent to `K`, because its handles give a complex with the same attaching maps up to homotopy. Its boundary
is not empty. Put `N = W x [0,1]^(n-4)`.

**Step 2. Closing up.** Triangulate the boundary of `N` as a PL manifold and pass to the barycentric subdivision, which is
flag. Suppose that `G` is word-hyperbolic. By `hyperbolic-reflection-group-trick` there is a closed aspherical `n`-manifold
`M` with word-hyperbolic fundamental group that retracts onto `N`. So `G` is a subgroup of `pi_1(M)`. As `N` is connected,
so is `M`.

**Part 1.** Apply Steps 1 and 2 to the group `G` of `torsion-free-nonsofic-hyperbolic-group`, which is word-hyperbolic, is not
sofic and has a finite two-dimensional classifying space. Subgroups of sofic groups are sofic
(`elek-szabo-sofic-permanence`), so `pi_1(M)` is not sofic. Residually finite groups are sofic, so it is not residually
finite either.

**Part 2.** Apply Steps 1 and 2 to the group `G_p` of `direct-finiteness-fails-in-every-positive-char`, which is
word-hyperbolic and has a finite two-dimensional classifying space. The elements `a, b` of `F_p[G_p]` lie in the larger ring
`F_p[pi_1(M)]`, which has the same unit element.

**Part 3.** Let `M` be a closed connected manifold of dimension at most 3. In dimension 0 and 1 the group is trivial or
infinite cyclic. Surface groups are residually finite (Hempel, *Residual finiteness of surface groups*, Proc. Amer. Math.
Soc. 32 (1972), 323). For closed 3-manifolds this is Hempel's theorem (*Residual finiteness for 3-manifolds*, in
*Combinatorial Group Theory and Topology*, Ann. of Math. Stud. 111, 1987, 379--396) together with Perelman's proof of the
geometrization conjecture. A nonorientable surface or 3-manifold has an orientable double cover, and a group with a residually finite
subgroup of finite index is residually finite. Residually finite groups are sofic, and group algebras of sofic groups over
every field are directly finite (Elek and Szabo, *Sofic groups and direct finiteness*, J. Algebra 280 (2004), 426--434).

**The three consequences listed in the claim.**

- *Loops.* As `pi_1(M)` is not residually finite, some `g != 1` lies in every normal subgroup of finite index. Every
  subgroup of finite index contains a normal one, so `g` lies in every subgroup of finite index and in all their conjugates.
  So every lift of a loop that represents `g`, to any finite cover, is closed. It is not contractible there, and it has the
  same length.
- *Linearity.* Finitely generated linear groups over a field are residually finite (Malcev). The fundamental group of a
  closed locally symmetric space of noncompact type is a discrete group of isometries of a symmetric space; a subgroup of
  finite index is linear through the adjoint representation of the identity component, which has trivial center. So it is
  residually finite.
- *Cube complexes.* Agol, *The virtual Haken conjecture*, Doc. Math. 18 (2013), Theorem 1.1, and Haglund and Wise, *Special
  cube complexes*, Geom. Funct. Anal. 17 (2008), Theorem 4.4, as used by Sandhu and Thom in their introduction.

**Another way in dimension 4.** The boundary of `W` is a closed 3-manifold, so it has a flag triangulation without empty
squares (Przytycki and Swiatkowski, Groups Geom. Dyn. 3 (2009), Corollary 2.14). With it Davis' original trick should
already give a hyperbolic group, by the same fineness argument. This is a remark and is not used.

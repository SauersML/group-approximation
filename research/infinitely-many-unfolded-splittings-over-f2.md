---
rg: 2
id: infinitely-many-unfolded-splittings-over-f2
kind: claim
title: A finitely presented torsion-free group that does not split over virtually abelian groups can have infinitely many unfolded splittings over free groups of rank 2
---

A splitting of `G` over `C` is called **unfolded** if `G` does not split over any
proper subgroup of `C`.

**Theorem.** There is a finitely presented torsion-free group `G` with subgroups `C_k`,
`k ∈ Z`, all free of rank 2, such that

1. `G` does not split over any virtually abelian group;
2. for every `k` the group `G` is an HNN extension with associated subgroup
   `C_k`, and this splitting is unfolded;
3. no two of the `C_k` are conjugate in `G`;
4. the splittings over `C_k` and `C_l` are hyperbolic-hyperbolic when
   `|k - l| >= 2`: neither group fixes a point in the Bass–Serre tree of the
   other splitting;
5. an automorphism `τ` of `G` carries the splitting over `C_k` to the one over
   `C_{k+1}`.

**The question.** This answers a question of Papasoglu, Problem 1.2 of the list
*JSJ Decompositions* of the American Institute of Mathematics
(aimpl.org/jsjdecomp/1): "Let G be a finitely presented group that does not split
over a virtually abelian group. Can G have infinitely many unfolded splittings
over distinct subgroups isomorphic to F_2?" The answer is yes. The remark under the
problem asks for families of hyperbolic-hyperbolic splittings. The splittings over
`C_{2k}`, `k ∈ Z`, are such a family, by part 4.

**The older print.** Question 7.5 in Bestvina's *Questions in Geometric Group Theory*
(version of July 2004), also by Papasoglu: "Is there a f.p. torsion-free group G that does
not split over a virtually abelian subgroup, but has infinitely many splittings over F_2?"
The answer is yes, by parts 1 to 3. This print does not ask for unfolded splittings, and
without that word there is a much easier example, found by our reader; see section 6 of
the proof. So the older print is not the harder one. A first version of this page had a
group with elements of order 2.

**The picture.** Over `Z`, infinite families of splittings that cross each other
come from the simple closed curves on a surface. Here they come from the arcs on
an annulus that join its two boundary circles, and `τ` is the Dehn twist. The
interior of the annulus carries the group `N = <u^2, s^2>`, one boundary circle
carries `<u^2, s>` and the other `<u, s^2>`. An arc that crosses from one side to
the other then carries the amalgam of these two over `N`, which is the free group
`<u, s>`. The closed curve carries `N × Z`, which is not virtually abelian.

## Status

Proved in `infinitely-many-unfolded-splittings-over-f2-proof`, read by one AI
reader. The torsion-free form was read by the same reader. No human expert has
checked it. The proof uses theorems of Osin on relatively hyperbolic groups,
Thurston's examples of closed hyperbolic 3-manifolds without incompressible surfaces,
and the theorem in the paper of Culler and Shalen that a 3-manifold group which acts
on a tree without a fixed point gives such a surface. We and the reader searched the
web for the question, for the problem list, and for infinite families of splittings
over free groups, and found no earlier answer. We
had no citation index, so papers that cite the list were not searched
systematically.

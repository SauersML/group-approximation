---
rg: 2
id: bending-along-walls-that-cross
kind: claim
title: A homomorphism can be bent along walls that cross each other, as long as the bending element commutes with its own translates at every crossing
root: true
distinct_from:
  two-orbifold-gap-attachment: that bends along a cut, a line whose translates are disjoint; here the translates may cross.
  small-mirror-tuples-fold-with-fixed-ends: that finds deformations by a quadratic form and the implicit function theorem; here the deformation is given by a formula.
---
**Setting.** A *space with walls* is a non-empty set X with a set of walls. A wall V is a partition of X into two non-empty halfspaces, and any two points are separated by only finitely many walls. Two walls *cross* if each halfspace of the first meets each halfspace of the second. G is a group that acts on X and permutes the walls. Fix a wall W, one of its halfspaces W^+, and suppose that no element of G exchanges the two sides of W. Let C be the stabiliser of W.

Let U be any group, pi: G -> U a homomorphism, and R in U an element that commutes with pi(C). For V = hW put R_V = pi(h) R pi(h)^-1 and V^+ = hW^+. Both are well defined. Assume

(Cr) R commutes with pi(h) R pi(h)^-1 for every h in G such that hW crosses W.

For x, y in X let A(x,y) be the product of the elements R_V^s over the walls V in the orbit GW that separate x from y, where s = 1 if y is in V^+ and s = -1 if not. The factors are ordered such that V stands to the left of V' whenever the halfspace of V' that contains y is a proper subset of the halfspace of V that contains y.

**Claim.**

1. A(x,y) does not depend on the choice of the order. A(x,y)A(y,z) = A(x,z), and A(gx,gy) = pi(g)A(x,y)pi(g)^-1.
2. For each o in X the formula pi_R(g) = A(o,go) pi(g) defines a homomorphism pi_R: G -> U. Another base point o' gives a conjugate homomorphism.
3. *(Boundary values are kept.)* Let P be a subgroup of G and y a point of X such that no wall in GW separates y from py, for all p in P. Then the restriction of pi_R to P is conjugate to that of pi, by A(o,y).
4. *(Unitary form.)* Let p_1 and p_2 be unitary representations of G on Hilbert spaces H and L. Let E in H and F in L be closed subspaces that are invariant under p_1(C) and p_2(C), and v: E -> F a unitary that intertwines the actions of C. Suppose that

(O) p_1(h)E is orthogonal to E and p_2(h)F is orthogonal to F, for all h in G such that hW crosses W.

For real t let R_t be the rotation of E + F by the angle t, x + vy -> (cos t x - sin t y) + v(sin t x + cos t y), extended by 1. Then R_t satisfies the assumptions for pi = p_1 + p_2. So pi_t := pi_{R_t} is a continuous path of representations of G on H + L that starts at p_1 + p_2. If dim E = r is finite, then pi_t(g) - pi(g) has rank at most 2r times the number of walls in GW that separate o from go.

**Special cases.** If no translate of W crosses W, the walls in GW are the edges of a tree, (Cr) is empty, and this is the usual bending of an amalgam or an HNN extension. For U the semidirect product of Z^(GW) and G, pi the inclusion of G and R the generator that belongs to W, pi_R encodes the well-known cocycle of a space with walls.

**A small example with walls that cross.** G = Z acts on X = Z by translation, W^+ = {0,2,3,4,...}. Then C is trivial, and h + W crosses W exactly for h = 1 and h = -1. Let U be the symmetric group of {0,1,2,3,4}, pi(1) = T: i -> i+1 mod 5, and R = (0 2). R commutes with TRT^-1 = (1 3), so (Cr) holds, but not with T^2RT^-2 = (2 4). Here A(0,1) = R_{-1}R_1R_0^-1 = (1 4)(1 3)(0 2), and pi_R(1) = A(0,1)T has cycles of lengths 3 and 2. So pi_R is not conjugate to pi.

**When bending does nothing.** If in part 4 E and F are orthogonal to *all* their translates by elements outside C, then pi_t is conjugate to pi. Indeed let Z_x be the unitary that is R_{t,V} on pi(h)(E+F) for the walls V = hW with x in V^+, and 1 on the orthogonal complement of these subspaces. Then A(x,y) = Z_x^-1 Z_y and Z_{gx} = pi(g)Z_xpi(g)^-1, so pi_t(g) = Z_o^-1 pi(g)Z_o. This applies to the regular representation with E = l^2(C). If E and F lie in the blocks of representations induced from a subgroup G_1 that contains C but no h with hW crossing W, then pi_t is induced from an ordinary bending over G_1. So the claim says something new when E is orthogonal to its crossing translates and overlaps with others, and is not of this induced form.

**What it is for.** A group may have no useful wall that is disjoint from its translates. Triangle groups are an example: by Serre they fix a vertex in every tree on which they act without inversion, so bending along disjoint walls gives only conjugate homomorphisms. The claim allows to bend along closed geodesics that cross themselves, inside a subspace that is orthogonal to its crossing translates. It does not say that such a subspace exists in a given representation, or that the path is not trivial. The path is exact, so no relation is disturbed at any time. Since U is an arbitrary group, the statement can also be used for permutations. How it could be used for the stability of triangle groups, and what is missing, is described in `triangle-groups-flexible-hs-stability`.

**Literature (searched 2026-12-16, WebSearch, two queries).** We found no source that states bending for walls that cross. The case of disjoint walls is classical (bending of Fuchsian and hyperbolic groups, twist flows). The proof is short, and the statement may be known to experts.

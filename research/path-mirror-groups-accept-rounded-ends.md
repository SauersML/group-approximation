---
rg: 2
id: path-mirror-groups-accept-rounded-ends
kind: claim
title: An almost representation of the group of a polygon with one free side can be made exact with any sufficiently fine rounding of its boundary pair, given in advance
distinct_from:
  path-mirrors-gap-gives-fixed-end-representation: that corrects a tuple which already has a spectral gap; here nothing is assumed about the almost representation.
  polygon-coxeter-groups-are-flexibly-hs-stable: that is stability of a closed polygon group; here the boundary values are prescribed.
---
**Setting.** B = < a, b | a^2 = b^2 = 1 > is the infinite dihedral group. The *angles* of a representation c of B are the numbers t in [0,pi] such that e^{it} is an eigenvalue of c(ab). Q is a path from a to b of length at least 3, and W_Q is its right-angled Coxeter group: generators of order 2 for the vertices, which commute if they are adjacent. B is a subgroup of W_Q.

*Rounding.* A *rounding function* is a Borel function p: [0,pi] -> [0,pi] with finitely many values, p(0) = 0 and p(pi) = pi. Put p^(e^{it}) = e^{ip(t)} and p^(e^{-it}) = e^{-ip(t)} for t in [0,pi]. For a representation c of B in a finite von Neumann algebra let

p[c](a) = c(a), p[c](b) = c(a) p^(c(ab)).

As c(a) conjugates c(ab) to its inverse, p[c] is again a representation of B, and p[c] = c if p(t) = t for all t. We have ||p[c](b) - c(b)|| <= sup|p(t) - t|; p[c](B) lies in c(B)'', so *everything that commutes with c(B) commutes with p[c](B)*; p[c](B)'' has finite dimension; and p[c] agrees with c on the spectral subspaces of c(ab) for e^{it}, e^{-it} with p(t) = t.

**Claim.** Let d_i -> infinity, let u be a non-principal ultrafilter, M the tracial ultraproduct of the M_{d_i} along u, pi: W_Q -> U(M) a homomorphism, X a finite subset of W_Q and e > 0. There are a finite set S in [0,pi] and h > 0 such that the following holds *for every rounding function p with |p(t) - t| <= h for all t and p(t) = t for t in S, and for every sequence (b_i) of representations of B on C^{d_i} with angles in p([0,pi]) that represents p[pi|B].*

For u-almost all i there are D_i with d_i <= D_i <= (1+e)d_i, a representation r_i of W_Q on C^{D_i} = C^{d_i} + C^{D_i-d_i} and a representation q_i of B with

r_i|B = b_i + q_i (direct sum), and lim_u ||p_i r_i(x) p_i - pi_i(x)||_2 <= e for x in X,

where p_i is the projection onto C^{d_i} and (pi_i(x)) represents pi(x).

**What it is for.** S and h are chosen before p and (b_i). So if several groups contain the same B, one can choose one rounding that all of them accept, and then the exact representations agree on B and fit together.

---
rg: 2
id: small-mirror-tuples-fold-with-fixed-ends
kind: claim
title: Many different small representations of a path of mirrors, sorted into two classes, fold into one irreducible representation, without moving the two end mirrors, once four extra dimensions are added
distinct_from:
  two-orbifold-gap-attachment: that connects a representation to a new one along a shared restriction to a cut subgroup; here the pieces need not share anything, and the connection comes from an indefinite quadratic form.
artifacts:
  - research/artifacts/ga-stability/fold_check.js
---
**Setting.** m >= 2, and P_m = < x_0,...,x_{m+1} | x_j^2 = 1, [x_j,x_{j+1}] = 1 (0 <= j <= m) > is the right-angled Coxeter group of a path. Its ends x_0, x_{m+1} generate an infinite dihedral group B. For 0 < t < pi let E_t be the irreducible representation of B in dimension 2 in which x_0x_{m+1} has the eigenvalues e^{it}, e^{-it}. An *angle* of a finite-dimensional representation of P_m is a number t in [0,pi] such that e^{it} is an eigenvalue of x_0x_{m+1}. Let w: P_m -> {1,-1} be the character with w(x_j) = -1 for all j.

**Claim.** Let 0 < t < pi, t not pi/2. There are two irreducible unitary representations z_+ and z_- of P_m on C^4 with angles t and pi - t only, and with the following property. Let R be the set of all irreducible finite-dimensional unitary representations of P_m that have neither t nor pi - t as an angle. Then R is the union of two sets R_+ and R_- (both invariant under equivalence, and Borel in each dimension) such that for each sign s, for all n >= 1 and all r_1,...,r_n in R_s with

r_i not equivalent to r_j and not equivalent to r_j (x) w, for i not j,

every neighbourhood of r_1 + ... + r_n + z_s in the space of representations of P_m on C^D, D = sum_i dim r_i + 4, contains an *irreducible* representation q with

q(x_0) = (r_1 + ... + r_n + z_s)(x_0) and q(x_{m+1}) = (r_1 + ... + r_n + z_s)(x_{m+1}).

**Why extra dimensions.** For 0 < f < pi/2 the group P_2 has an irreducible representation of dimension 6 with the angles pi - f, pi - f, pi - 2f. In the experiment below, a direct sum of two such representations with different f does not become irreducible by small changes that keep x_0 and x_3. Four extra dimensions, for any number n of pieces, remove the obstruction. The reason: a piece r that is equivalent to r (x) w defines a quadratic form on the space of its infinitesimal connections with z_s, and this form is nondegenerate and, for a suitable sign s, takes both signs. For the other pieces there is no such obstruction.

**Evidence (not used in the proof).** The script in the artifacts treats the index-two picture, triples of reflections r_1, r_2, r_3 with fixed product: two rigid triples in dimension 3 plus the character (-1,-1,-1) move to an irreducible triple in dimension 7 with the same product, up to rounding. Without the character the same search ends in decomposable triples.

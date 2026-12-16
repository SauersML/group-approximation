---
rg: 2
id: doubles-over-branching-kazhdan-pairs-nonhyperlinear
kind: claim
title: "If two Kazhdan subgroups A, D of a group P branch into each other and D is not contained in A, then the double of P over A is not hyperlinear"
distinct_from:
  infranormal-kazhdan-doubles-are-not-hyperlinear: "That needs one infranormal Kazhdan subgroup of a Kazhdan group and rests on the theorem on internal commutants; this needs a branching pair, no property of the ambient group, and does not use that theorem."
  wreath-amalgam-over-the-cube-is-not-hyperlinear: "There the pair commutes and arises in the amalgam; here the pair is given in one factor and need not commute, so the factor may be residually finite."
---

Let `(A, D)` be a branching pair in a group `P`, in the sense of `branching-kazhdan-pairs-have-equal-commutants`, and suppose that `A` and `D` have property (T) and that `D` is not contained in `A`. Then the double `P *_A P` is not hyperlinear, so not sofic.

More precisely, there are `g` in `P` outside `A` with `gAg^(-1) >= A`, and `h` in `D` outside `A`. If `g_1, g_2` denote the copies of `g`, and `h_1` the first copy of `h`, then the element `[h_1, g_1 g_2^(-1)]` is different from 1, and every homomorphism from the double to the unitary group of a tracial ultraproduct of matrix algebras, over a nonprincipal ultrafilter on the natural numbers, kills it.

**Finitely presented configurations.** Every such pair is the image of one in a finitely presented group: there are a finitely presented group `P^` with a branching pair `(A^, D^)` of groups with property (T), `D^` not contained in `A^`, and a homomorphism `P^ -> P` that maps `A^` onto `A` and `D^` onto `D`.

---
rg: 2
id: non-mf-via-the-ordering-of-eigenvalues
kind: route
title: "Dead. Let the relations of a group force a cyclic chain of strict inequalities between eigenvalues"
target: nonhyperlinear-property-t-free-explicit-mf-witness
requires:
  - some-group-has-contradictory-eigenvalue-lists
---

**This road is closed.** The obstacle is a theorem: `eigenvalue-lists-never-obstruct-mf`.

**The idea.** Finite matrices have ordered lists of eigenvalues, and for a product the lists of the factors obey inequalities (Weyl, Ky Fan, Horn, and their versions for unitary matrices). Find a group whose relations chain such inequalities into `x < x`.

**How far it got.** Conjugate elements must have the same list, powers have the powers of the list, and each relation gives a set of inequalities. So a contradiction would be a finite calculation with lists of numbers.

**Where it dies.** There is one choice of lists that satisfies everything in every group: spread the eigenvalues evenly over the roots of unity that the order of the element allows. A single relation lives in a polygon group. Polygon groups are residually finite, so their finite quotients give matrices with exactly these lists.

**What would be needed instead.** An argument that goes around a cycle of relations with shared matrices, so that the position of the eigenvectors matters and not only the eigenvalues. Sharing without a cycle doesn't help: part 4 of the theorem.

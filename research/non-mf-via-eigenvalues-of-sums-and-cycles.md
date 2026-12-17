---
rg: 2
id: non-mf-via-eigenvalues-of-sums-and-cycles
kind: route
title: "Dead for hyperlinear groups. Let the relations force contradictory eigenvalue inequalities for sums, or around a cycle of shared matrices"
target: nonhyperlinear-property-t-free-explicit-mf-witness
requires:
  - some-hyperlinear-group-breaks-a-matrix-law-statement
---

**This road is closed for hyperlinear groups.** The obstacle is a theorem: `matrix-law-statements-hold-in-hyperlinear-groups`.

**The idea.** `non-mf-via-the-ordering-of-eigenvalues` is dead for products, one relation at a time. Two things were left open there: eigenvalues of sums such as `u_g + u_g* + u_h + u_h*`, and several relations that share matrices in a cycle. Look for a contradiction there.

**Where it dies.** In the von Neumann algebra of the group all relations hold exactly, and the elements other than 1 stay far from 1. If the group is hyperlinear, every closed statement about eigenvalue distributions that is true for matrices of all sizes is true there as well. So these statements never contradict each other. For inequalities about one sum of two elements this holds for every group.

**What is not closed.**
- *Groups that are not hyperlinear.* There the road would give a new proof that a group is not hyperlinear, and a bridge from the average to the operator norm would still be needed.
- *Statements that count single eigenvalues*, such as "if `p(u)` has no eigenvalue at all in the interval `I`, then ...". They are not closed under convergence of distributions. For a hyperlinear group a proof has to use one of these. The spectral gap of property (T), applied to conjugation on matrices, is an example. We are looking for one that does not speak about fixed vectors.

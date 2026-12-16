---
rg: 2
id: fpbs-tree-product-two-point-norm-is-spherical-sum-proof
kind: route
title: "Schur's test with the ground-state spherical function from above, a corner of the joint spectrum from below"
target: fpbs-tree-product-two-point-norm-is-spherical-sum
requires: []
---

The proof is written out on the page of the claim, Steps 1 to 4.

- **Step 1.** On one tree the sum over a sphere is a polynomial in the adjacency operator, and the function `φ_a(d(o, .))` is an eigenfunction of it.
- **Step 2.** The product of these functions is positive and an eigenfunction of `K_f` with eigenvalue `σ(f)`. Schur's test gives `||K_f|| <= σ(f)`.
- **Step 3.** The adjacency operators along the factors commute, and their joint spectrum is the product of the intervals `[-2 sqrt(a_i - 1), 2 sqrt(a_i - 1)]`. For finite `f` the value at the upper corner is `σ(f)`, so `||K_f|| >= σ(f)`. For general `f >= 0` take monotone limits.
- **Step 4.** Percolation is invariant under the product of the automorphism groups of the trees, so its two-point function depends only on the vector of distances.

The one input from outside is Kesten's theorem on the spectrum of a regular tree. In Step 1 the recurrence `A A_m = A_(m+1) + (a-1) A_(m-1)` holds from `m = 2` on; for `m = 1` the line before it applies. The page said "`m >= 1`" until 16 December 2026; nothing else depended on it.

**Reading.** One AI agent that had not written this read the proof line by line on 16 December 2026 and found no gap. Its remarks on the wording are worked in and have not been read again. See the review of this route.

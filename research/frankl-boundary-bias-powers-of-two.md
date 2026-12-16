---
rg: 2
id: frankl-boundary-bias-powers-of-two
kind: claim
title: The boundary-bias inequality holds in every dimension for all sets whose size is a power of two
---
Notation as in frankl-boundary-bias: A is a subset of {-1,1}^n, |A| = k <= 2^(n-1), ∂A its edge boundary, d_i = |{x in A : x_i = 1}| - |{x in A : x_i = -1}|, e(k) the largest number of edges inside a k-subset, and b(k) = nk - 2e(k) the smallest edge boundary of a k-subset.

Statement.
(a) If k is a power of two then |∂A| + sum_i |d_i| >= b(k) + k. If moreover k <= 2^(n-4), then already |∂A| + max_i |d_i| >= b(k) + k.
(b) Let g(k) = k log2 k - 2e(k). Then 0 <= g(k) <= (2 - log2 3) k, and for every k <= 2^(n-4) and every A of size k, |∂A| + max_i |d_i| + g(k) >= b(k) + k. So the inequality |∂A| + sum_i |d_i| >= b(k) + k holds for all A with k <= 2^(n-4) and sum_i |d_i| - max_i |d_i| >= g(k), in particular if this difference is at least 0.4151 k.

Meaning. This proves frankl-boundary-bias at infinitely many densities in all dimensions, and up to an error of at most 0.4151 k at all densities up to 1/16. What remains open there is the exact inequality for sizes that are not powers of two. The densities between 1/3 and 1/2, which matter for Frankl's conjecture, contain only one power of two, 1/2, so there is no new case of Frankl's conjecture here.

---
rg: 2
id: frankl-max-bias-edge-isoperimetry
kind: claim
title: A k-set with at most a sixteenth of the vertices of the n-cube has edge boundary at least k log2(2^n/k) + k minus its largest coordinate imbalance
artifacts: [research/artifacts/frankl/max_bias_check.py]
---
Statement. Let A be a nonempty subset of {-1,1}^n with |A| = k <= 2^(n-4). Let ∂A be the set of cube edges with exactly one end in A and d_i = |{x in A : x_i = 1}| - |{x in A : x_i = -1}|. Then

    |∂A| >= k log2(2^n/k) + k - max_i |d_i|.

Meaning. The classical edge-isoperimetric inequality is |∂A| >= k log2(2^n/k), with equality for subcubes. The theorem says how much more a set must pay if it is not concentrated on one side of some coordinate. Since |d_i| = k - 2(number of points of A on the smaller side of coordinate i), it reads: if |∂A| = k log2(2^n/k) + l, then some half-cube {x_i = 1} or {x_i = -1} contains all but at most l/2 points of A.

It is sharp when k is a power of two: a subcube has max |d_i| = k and |∂A| = k log2(2^n/k), and the union of two opposite subcubes C and -C with at least two fixed coordinates has all d_i = 0 and |∂A| = k log2(2^n/k) + k. In particular every set of size k <= 2^(n-4) with all d_i = 0 satisfies |∂A| >= k log2(2^n/k) + k.

Related published results, and what is new. Write b(k) for the smallest edge boundary of a k-set; b(k) >= k log2(2^n/k), with equality for powers of two.
- Ellis and Leader (https://arxiv.org/abs/1609.04270, Theorem 3): |∂A| >= b(k) + |A ∩ (-A)| for every A with k <= 2^(n-1). For A = -A this is stronger than the present bound and holds in a larger range. The present bound needs no symmetry.
- Ellis (Almost isoperimetric subsets of the discrete cube, https://arxiv.org/abs/1310.8179). Write |∂A| = k log2(2^n/k) + epsilon k. If epsilon is below a small absolute constant, his Lemma 6 gives a half-cube that contains all but a fraction of about 0.621 epsilon of A, and his Theorem 8 is stronger than the present bound for small epsilon. For epsilon >= 1 the present bound is trivial. So the new content is the middle range of epsilon, with the sharp constant 1/2.
- Ellis, Keller and Lifshitz (https://arxiv.org/abs/1612.06680, Theorem 1.5): |A Δ G| <= C(|∂A| - b(k)) for some copy G of the initial segment of size k. For k <= 2^(n-1) this gives |∂A| >= b(k) + (k - max |d_i|)/C. Their C is very large (Remark 9.1), and they conjecture C = 2 (Conjecture 10.1). Even C = 2 would give only half of the coefficient here. In the other direction, the present bound says nothing about the distance to G inside the half-cube.
- Keevash and Long (https://arxiv.org/abs/1703.10122) treat every size of the excess, with a weaker conclusion.
We found no published result that implies the statement, for all k or for powers of two (searched on 2026-12-16: arXiv and the open web, for stability of the edge-isoperimetric inequality, influences, and balanced sets).

The bound can fail for larger sets: for n = 4 and k = 7 there is a set for which |∂A| is smaller than k log2(2^n/k) + k - max |d_i| (section Attempts of frankl-boundary-bias; it is Example 1.6 of Ellis, Keller and Lifshitz with n = s = 4, t = 2). For 2^(n-2) in place of 2^(n-4) there are only notes, not reviewed and not continued: cube-max-bias-edge-isoperimetry-quarter. In that range even |∂A| >= b(k) + k - max |d_i| had no counterexample in short searches (evidence only). Just above that range it fails, for n = 5 and k = 11.

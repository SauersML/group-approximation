---
rg: 2
id: frankl-boundary-bias-with-constant
kind: claim
title: In every dimension the edge boundary plus the sum of coordinate imbalances exceeds the isoperimetric minimum by a constant fraction of the size
---
Statement. Let c = 1/(15e), where e = 2.718... For every n, every k <= 2^(n-1) and every subset A of {-1,1}^n with |A| = k,

    |∂A| + sum_i |d_i| >= b(k) + c k.

Here ∂A is the edge boundary, d_i = |{x in A : x_i = 1}| - |{x in A : x_i = -1}|, and b(k) is the smallest edge boundary of a k-subset. In particular a set with all d_i = 0 has edge boundary at least b(k) + c k.

Meaning. This is frankl-boundary-bias with c in place of 1, for all n. It says that a set that is balanced in every coordinate cannot be close to optimal in the edge-isoperimetric inequality. The proof bounds the gain along a decision tree. That method cannot give a constant above 3/4, by the example in the section Attempts of frankl-boundary-bias. It does not by itself give a new case of Frankl's conjecture.

Known before, up to the constant. Ellis, Keller and Lifshitz (On the structure of subsets of the discrete cube with small edge boundary, Discrete Analysis 2018:9, https://arxiv.org/abs/1612.06680, Theorem 1.5) show that a k-set A with |∂A| <= b(k) + l differs from a copy G of the initial segment in at most C l points, for an absolute constant C. For k <= 2^(n-1), G lies in a half-cube, so some coordinate i has |d_i(A)| >= k - C l, and therefore |∂A| + max_i |d_i| >= b(k) + k/C. This is stronger in form, with the maximum in place of the sum. Their constant is very large (Remark 9.1), and they conjecture C = 2, which would give 1/2 here. New here are only the explicit constant 1/(15e) = 0.0245... and the short proof.

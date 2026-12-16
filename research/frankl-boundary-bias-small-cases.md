---
rg: 2
id: frankl-boundary-bias-small-cases
kind: claim
title: The boundary-bias inequality holds in all dimensions up to six, and in every dimension for sets of density one half, one quarter and one eighth
---
Notation as in frankl-boundary-bias: A is a subset of {-1,1}^n of size k <= 2^(n-1), ∂A its edge boundary, d_i = |{x in A : x_i = 1}| - |{x in A : x_i = -1}|, D = sum_i |d_i|, and b(k) is the smallest edge boundary of a k-subset. The inequality in question is

    |∂A| + D >= k + b(k).                                   (*)

Statement.
(A) (*) holds for every A when n <= 6.
(B) (*) holds for every n when k is 2^(n-1), 2^(n-2) or 2^(n-3).
(C) For every n, let r be the number of x in A with -x not in A. Then (*) holds if all |d_i| <= 2^(n-2) and (n-3) D >= (n-6) r. It also holds if r <= D and r <= 2^(n-2). It also holds if k <= 2^(n-2) and k + b(k) <= 5 r.

So a counterexample needs n >= 7. By (C), if moreover all |d_i| <= 2^(n-2), it has D < (n-6)r/(n-3) < r.

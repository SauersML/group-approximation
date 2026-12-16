---
rg: 2
id: frankl-twisted-ellis-leader
kind: claim
title: The Ellis-Leader boundary bound holds for every cube subset up to a correction from its odd part and a chosen odd sign function of small correlation
---
Notation. For A in {-1,1}^n put f = 2·1_A - 1, beta = |A|/2^n, m = 1 - 2 beta, I(f) = total influence, f^(S) the Fourier coefficients, b_i = f^({i}), B = sum |b_i|. Let phi(x) = (f(x) - f(-x))/2 be the odd part; it takes values -1, 0, 1. Write x^j for x with coordinate j reversed. Let F(x) = sum_{j>=0} 2^(1-j) dist(2^j x, Z) and g(x) = 2x + F(x).

(a) Let beta <= 1/2 and let psi be an odd function from {-1,1}^n to {-1,1}. Put e = E[phi psi]. If beta + |e|/2 <= 1/2 then

    I(f) >= g(beta) - |e| - sum_j E[ phi(x) phi(x^j) 1{psi(x) ≠ psi(x^j)} ].

(b) Taking psi = x_l: if |b_l| <= m then

    I(f) + |b_l| >= g(beta) - sum_{|S| odd} f^(S)^2 + 2 sum_{|S| odd, l in S} f^(S)^2.

(c) Suppose 1/3 <= beta < 1/2, B > 0 and I(f) + B <= 2. Then for every coordinate l, the sets S of odd size at least 3 that contain l carry less than half of the total weight sum f^(S)^2 over sets of odd size at least 3.

Meaning. For A = -A, (a) is the Ellis-Leader bound itself. In general it gives one lower bound for each odd psi with |E[phi psi]| <= 1 - 2 beta. By the argument in frankl-dense-one-third-via-boundary-bias, a counterexample to Frankl's conjecture of density in [1/3, 1/2) gives a function with I(f) + B <= 2 and all b_i > 0, so (c) restricts such counterexamples. No function satisfying the hypotheses of (c) is known, and there is none for n <= 4 (exhaustive check). If frankl-boundary-bias holds, such a function must have I(f) + B = 2 exactly. So (c) may be empty. For density at least 17/48 it is already covered by Theorem 2 of Long (https://hexagonmath.org/2612.01185, unrefereed), so it can only matter between 1/3 and 17/48.

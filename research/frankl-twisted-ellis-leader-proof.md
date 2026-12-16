---
rg: 2
id: frankl-twisted-ellis-leader-proof
kind: route
title: Move the odd part of the set to an even sign pattern and apply the Ellis-Leader bound to the two antipodal sets this creates
target: frankl-twisted-ellis-leader
requires: [frankl-ellis-leader-antipodal]
---
For a real function h on the cube let I(h) = (1/4) sum_j E[(h(x) - h(x^j))^2] = sum_S |S| h^(S)^2. It is a quadratic form, and for h = 2·1_A - 1 it is the total influence.

Midpoint inequality for F. Let e(k) be the largest number of edges inside a k-subset of a cube; it is attained by initial segments (the edge-isoperimetric theorem of Harper, Bernstein and Hart), and e(p+q) >= e(p) + e(q) + min(p,q) for all p, q (put optimal nested segments of sizes p and q in two parallel facets). Let x = p/2^N and y = q/2^N. In the N-cube an initial segment of size p has Np - 2e(p) boundary edges, so F(x) = 2(Np - 2e(p))/2^N, and F((x+y)/2) = 2((N+1)(p+q) - 2e(p+q))/2^(N+1). This gives

    F((x+y)/2) <= (F(x) + F(y))/2 + |x - y|.          (1)

Proof of (a). Let C = {x : f(x) = f(-x) = 1} and N = {x : f(x) = -f(-x)}. Then f = G + phi with G even, equal to 1 on C, 0 on N and -1 elsewhere, and phi is supported on N with values ±1 there. Let sigma = phi psi. It is even, supported on N, with values ±1 there. The functions f_1 = G + sigma and f_2 = G - sigma take values ±1 and are even. They are the sign functions of the antipodal sets C ∪ {sigma = 1} and C ∪ {sigma = -1}. Their means are E G ± e and E G = E f = 2 beta - 1, so the two densities are beta ± e/2.

The forms: G is even and phi odd, so their Fourier supports are disjoint and I(f) = I(G) + I(phi). Also I(f_1) + I(f_2) = 2 I(G) + 2 I(sigma). Since phi^2 = sigma^2 everywhere,

    I(phi) - I(sigma) = (1/2) sum_j E[ sigma(x) sigma(x^j) - phi(x) phi(x^j) ]
                      = (1/2) sum_j E[ phi(x) phi(x^j) (psi(x) psi(x^j) - 1) ]
                      = - sum_j E[ phi(x) phi(x^j) 1{psi(x) ≠ psi(x^j)} ].

So we have the exact identity

    I(f) = (I(f_1) + I(f_2))/2 - sum_j E[ phi(x) phi(x^j) 1{psi(x) ≠ psi(x^j)} ].     (2)

Both densities are at most 1/2 by hypothesis. By frankl-ellis-leader-antipodal, I(f_1) + I(f_2) >= g(beta + e/2) + g(beta - e/2). The linear parts of g average exactly, and (1) with |x - y| = |e| gives (g(beta + e/2) + g(beta - e/2))/2 >= g(beta) - |e|. Insert this in (2).

Proof of (b). For psi = x_l only j = l contributes, and E[phi psi] = b_l. The sum is E[phi(x) phi(x^l)] = sum_{|S| odd} f^(S)^2 (1 - 2·1{l in S}), since phi^(S) = f^(S) for odd |S| and 0 otherwise. The condition beta + |b_l|/2 <= 1/2 is |b_l| <= m.

Proof of (c). Put a_i = |b_i|. First, a_l <= m for every l. Parseval gives sum_{S ≠ ∅} f^(S)^2 = 1 - m^2, so I(f) >= 2(1 - m^2) - sum a_i^2, and I(f) + B <= 2 gives sum a_i(1 - a_i) <= 2m^2. The means of f on the two halves x_l = ±1 are f^(∅) ± b_l and lie in [-1,1], so a_l <= 1 - m. Suppose a_l > m. On the interval (m, 1 - m] the function a(1-a) is at least m(1 - m), and m(1-m) >= 2m^2 because m <= 1/3. So a_l(1 - a_l) >= 2m^2, equality must hold throughout, and in particular m(1 - m) = 2m^2 with m > 0, so m = 1/3 and beta = 1/3. But beta is a dyadic rational. So a_l <= m.

Now let O be the sum of f^(S)^2 over odd |S| >= 3 and O_l the part with l in S. In (b) the sets of size one contribute - sum_i a_i^2 + 2 a_l^2. So

    I(f) + B >= g(beta) + sum_{i ≠ l} a_i(1 - a_i) + a_l^2 - O + 2 O_l.

As g(beta) >= 2 for 1/3 <= beta <= 1/2 (proved below), 2 O_l >= O would give I(f) + B >= 2 + sum_{i≠l} a_i(1-a_i) + a_l^2. Every a_i is at most m < 1 and some a_i is positive, so the right side exceeds 2, a contradiction. Hence 2 O_l < O.

g >= 2 on [1/3, 1/2]: F(y) = 2 dist(y,Z) + F(2y)/2, so for 1/4 <= y <= 1/2, F(y) = 1 + F(4y-1)/4 and g(y) - 2 = (g(4y-1) - 2)/4. For y > 1/3 each step multiplies the distance to 1/3 by four, so some iterate z lies in [1/2, 1], where F(z) >= 2(1 - z) and g(z) >= 2; so g(y) >= 2. At y = 1/3 the identity gives g(1/3) = 2.

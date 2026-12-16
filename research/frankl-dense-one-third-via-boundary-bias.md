---
rg: 2
id: frankl-dense-one-third-via-boundary-bias
kind: route
title: The boundary-bias inequality and Karpas's shadow bound give Frankl's conjecture at density one third
target: frankl-dense-one-third
requires: [frankl-boundary-bias, frankl-karpas-external-shadow]
---
Let F be a counterexample with |F| >= 2^n/3. We may add the empty set: this keeps F union-closed with union [n], raises |F| and keeps every element in fewer than half of the members. If n = 1 then F = {∅, {1}} and 1 lies in half of the members, so n >= 2.

Notation. Let H be the family of complements of members of F, as a subset of {-1,1}^n with x_i = 1 meaning membership. H is closed under intersection. Put f = 2·1_H - 1, beta = |H|/2^n and b_i = E[f x_i]. Element i lies in fewer than half of the members of F exactly when it lies in more than half of the members of H, that is, b_i > 0. So all b_i > 0. Write B = sum b_i and let I(f) be the total influence, which is 2|∂H|/2^n.

The identity I(f) + B = 4 |T| / 2^n. Let I_i^+ (I_i^-) be the fraction of edges in direction i whose upper end only (lower end only) lies in H. Then b_i = I_i^+ - I_i^- and I(f) = sum (I_i^+ + I_i^-), so I(f) + B = 2 sum_i I_i^+. A set y outside H has at most one i with y ∪ {i} in H: if there were two, i and j, the intersection of y ∪ {i} and y ∪ {j} would be y and would lie in H. So sum_i I_i^+ = |T|/2^(n-1), where T is the set of y outside H with some y ∪ {i} in H. Taking complements, |T| is the number of sets outside F that cover a member of F. By frankl-karpas-external-shadow, |T| <= 2^(n-1), and trivially |T| <= 2^n - |H|. As I(f) + B = 2 |T|/2^(n-1) = 4 |T|/2^n, we get I(f) + B <= min(2, 4(1 - beta)).

Case beta > 1/2. Fourier expansion gives I(f) = sum_S |S| f^(S)^2 >= 2(1 - f^(∅)^2) - sum b_i^2 = 8 beta(1 - beta) - sum b_i^2. As 0 < b_i <= 1, I(f) + B >= 8 beta(1 - beta), which exceeds 4(1 - beta) unless beta = 1. If beta = 1 then f is constant and b_i = 0. Both are impossible.

Case 1/3 <= beta <= 1/2. Let k = |H| and d_i = 2^(n-1) b_i, a positive integer. F has no one-element member: if {i} is in F, then A -> A ∪ {i} maps the members without i injectively to members with i, so i is in at least half of them. Since ∅ is in F, the full set y = [n] lies in H, and none of its n neighbours [n] minus {i} does. Put H' = H minus {y}. Removing an isolated vertex removes n boundary edges, and each d_i >= 1 drops by exactly one, so

    |∂H'| + sum |d_i(H')| = |∂H| + sum d_i - 2n.

Apply frankl-boundary-bias to H', of size k - 1 < 2^(n-1). In binary order, vertex number k - 1 (counting from 0) has s neighbours among the earlier ones, s being its number of binary ones, so b(k) - b(k-1) = n - 2s <= n. Hence

    |∂H| + sum d_i >= 2n + (k - 1) + b(k-1) >= k + b(k) + n - 1 > k + b(k),

the last step because n >= 2. Dividing by 2^(n-1) gives I(f) + B > g(beta), since b(k)/2^(n-1) = F(beta) and k/2^(n-1) = 2 beta.

It remains to see that g(y) >= 2 for 1/3 <= y <= 1/2. We have F(y) = 2 dist(y,Z) + F(2y)/2. For 1/4 <= y <= 1/2 two steps give F(y) = 1 + F(4y - 1)/4, so g(y) - 2 = (g(4y - 1) - 2)/4. If y > 1/3, the map y -> 4y - 1 multiplies the distance to 1/3 by four, so some iterate z lies in (1/2, 1] or equals 1/2, all earlier ones being in (1/3, 1/2). There F(z) >= 2(1 - z), so g(z) >= 2 and therefore g(y) >= 2. At y = 1/3 the identity gives g(1/3) = 2 directly.

So I(f) + B > 2, against I(f) + B <= 2. No counterexample exists.

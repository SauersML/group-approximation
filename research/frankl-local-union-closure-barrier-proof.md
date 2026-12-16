---
rg: 2
id: frankl-local-union-closure-barrier-proof
kind: route
title: Glue a full cube to a small family at distance R and iterate; at distance two and density one half, count edges
target: frankl-local-union-closure-barrier
requires: []
---
## Proof of (a)

Fix R >= 2. Call F good on a finite ground set V if F is R-locally union-closed, contains the empty set, and every element of V lies in at least one but in fewer than half of the members of F. Write phi(F) = |F|/2^|V|.

Start. V = {1, ..., R+1}, F_0 = {∅, {1, ..., R}, {R+1}}. The last two sets are at distance R + 1, and a union with ∅ gives nothing new. So F_0 is R-locally union-closed. Every element lies in exactly one of the three members. So F_0 is good, with phi = 3/2^(R+1).

Step. Let F be good on V, and let E be a set of R new elements. On V ∪ E put

    F' = {X : X ⊂ V} ∪ {E ∪ Y : Y in F}.

F' is good:
- Closure. Two subsets of V have their union in V. For E ∪ Y and E ∪ Y' the distance is |Y Δ Y'|, and the union is E ∪ (Y ∪ Y'), which is in F' if the distance is at most R. For X ⊂ V and E ∪ Y the distance is R + |X Δ Y|. It is at most R only if X = Y, and then the union is E ∪ Y, a member.
- Frequencies. |F'| = 2^|V| + |F|. An element of E lies in |F| members, at least one. F is not the family of all subsets of V, since in that family every element lies in exactly half of the members (V is not empty). So |F| < 2^|V| and |F| < |F'|/2. An element of V lies in 2^(|V|-1) members of the first kind and in fewer than |F|/2 of the second, so in fewer than |F'|/2, and in at least one.
- The empty set is in F'.

Density. phi(F') = (1 + phi(F))/2^R. Let delta = 1/(2^R - 1), so that delta = (1 + delta)/2^R. Then phi(F') - delta = (phi(F) - delta)/2^R. At the start 3/2^(R+1) > delta, because this says 3·2^R - 3 > 2·2^R, that is 2^R > 3. So all families obtained by repeating the step have density above delta. Their ground sets have R + 1 + tR elements, t = 0, 1, 2, ....

## Proof of (b)

Suppose every element lies in fewer than half of the members. Let H be the family of complements, seen as a subset of {-1,1}^n with x_i = 1 for membership, f = 2·1_H - 1, beta = |H|/2^n = |F|/2^n >= 1/2, b_i = E[f x_i] and I(f) = sum_S |S| f^(S)^2 the total influence. Each element lies in more than half of the members of H, so b_i > 0; also b_i <= 1. If A, B are in H and |A Δ B| <= 2 then A ∩ B is in H.

Let I_i^+ and I_i^- be the fractions of edges in direction i of which only the upper, respectively only the lower end is in H. Then b_i = I_i^+ - I_i^- and I(f) = sum_i (I_i^+ + I_i^-), so I(f) + sum b_i = 2 sum_i I_i^+. A set y outside H has at most one i, not in y, with y ∪ {i} in H: for two such elements i, j the sets y ∪ {i} and y ∪ {j} have distance 2 and intersection y. There are 2^n - |H| sets outside H, and 2^(n-1) edges in each direction. So sum_i I_i^+ <= (2^n - |H|)/2^(n-1) = 2(1 - beta), and

    I(f) + sum b_i <= 4(1 - beta).

On the other hand f^(∅) = 2 beta - 1 and sum_S f^(S)^2 = 1, so

    I(f) >= 2(1 - f^(∅)^2) - sum b_i^2 = 8 beta (1 - beta) - sum b_i^2.

Together: 4(1 - beta)(2 beta - 1) + sum_i b_i(1 - b_i) <= 0. Every term is at least 0, so b_i is 0 or 1 for every i, hence b_i = 1 for every i. Then f = x_i for every i, so n = 1 and H = {{1}}, that is F = {∅}. But then the element 1 lies in no member of F, against the hypothesis.

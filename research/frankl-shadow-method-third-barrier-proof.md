---
rg: 2
id: frankl-shadow-method-third-barrier-proof
kind: route
title: Two opposite initial segments, with four vertices changed, stay below two at every density below one third
target: frankl-shadow-method-third-barrier
requires: []
---
Notation. dist is the distance to the nearest integer, F(x) = sum_{j>=0} 2^(1-j) dist(2^j x), g(x) = 2x + F(x). The series converges uniformly, so F and g are continuous. F(x) = 2 dist(x) + F(2x)/2, and F has period 1.

Step 1: an initial segment of dyadic density t has influence F(t). Let S be the first t 2^n vertices of the cube in binary order. The edges in the direction of bit j (j = 0 the leading bit) pair the two halves of each block of 2^(n-j) consecutive vertices. Only the last, partly filled block contributes boundary edges, and it contributes min(r, 2^(n-j) - r), r being its number of filled vertices. This is 2^(n-j) dist(2^j t). Summing over j < n and multiplying by 2/2^n gives F(t), since dist(2^j t) = 0 for j >= n.

Step 2: g(y) < 2 for 0 <= y < 1/3. First, 2 dist(x) + dist(2x) <= 1 for all x (it is 4x on [0,1/4] and 1 on [1/4,1/2], then symmetric), so F(x) <= 1 + F(4x)/4, and as F is bounded, sup F <= 4/3. If y < 1/4 then F(y) = 2y + F(2y)/2 <= 2y + 2/3, so g(y) <= 4y + 2/3 < 2. If 1/4 <= y < 1/3 then F(y) = 2y + (1 - 2y) + F(4y)/4 = 1 + F(4y - 1)/4, so g(y) - 2 = 2y - 1 + F(4y-1)/4 = (g(4y - 1) - 2)/4. Here 0 <= 4y - 1 < 1/3, and the distance to 1/3 has been multiplied by four. So after finitely many steps the point lies in [0, 1/4), where g < 2. Hence g(y) < 2.

Step 3: an antipodal set. Let beta in (0,1/3) be dyadic and n so large that n >= 5, beta 2^(n-1) is an integer at least 2, and beta + 2/2^n < 1/3. Write vertices as bit strings, bit 0 meaning x_i = -1. Let S be the first beta 2^(n-1) + 1 vertices in binary order and A_0 = S ∪ (-S). The density of S is below 1/6 < 1/4, so S lies where the first two bits are 00 and -S where they are 11. So S and -S are disjoint and no edge joins them. Hence A_0 has beta 2^n + 2 elements, density beta' = beta + 2/2^n, and by Step 1 its influence is 2 F(beta'/2) = 2 (beta' + F(beta')/2) = g(beta'). As A_0 = -A_0, the sums d_i = sum_{x in A_0} x_i all vanish.

Step 4: making every bias positive. S contains the vertices with binary numbers 0, 1, 2. Remove these three from A_0 and add the vertex w with first bits 01, last bits 11 and zeros between; w is not in A_0 because of its first two bits. The result A has exactly beta 2^n elements. Removing vertices 0, 1 and 2 adds 3 to d_i, except for the last two coordinates, where it adds 1. Adding w adds -1 to the first coordinate, +1 to the second, -1 to the middle ones and +1 to the last two. So d = (2, 4, 2, ..., 2), and b_i = 2 d_i / 2^n > 0 for every i. The sum of the b_i is (4n + 4)/2^n. Only edges at the four changed vertices change status, at most 4n edges, so the influence changes by at most 8n/2^n. Therefore

    I(f) + sum b_i <= g(beta + 2/2^n) + (12 n + 4)/2^n,

which tends to g(beta) < 2 as n grows, because g is continuous. This proves the claim.

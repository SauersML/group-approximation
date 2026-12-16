---
rg: 2
id: frankl-ellis-leader-antipodal-source
kind: route
title: Theorem 2 of Ellis and Leader, rewritten with the Takagi function
target: frankl-ellis-leader-antipodal
requires: []
---
Citation. Ellis and Leader, https://arxiv.org/abs/1609.04270 (European J. Combin. 70 (2018) 149-154), Theorem 2: if A is an antipodal family of subsets of [n], then |∂A| >= |∂(I ∪ I')|, where I is the initial segment of the binary order of size |A|/2 and I' its antipode. There is no restriction on the size of A.

Translation. Let k = |A| = x 2^n <= 2^(n-1), and let I be the first k/2 vertices in binary order, of density x/2 <= 1/4.

An initial segment of density t has 2|∂|/2^n = F(t): the edges in the direction of bit j (j = 0 the leading bit) pair the halves of each block of 2^(n-j) consecutive vertices, and only the last, partly filled block contributes, namely min(r, 2^(n-j) - r) = 2^(n-j) dist(2^j t, Z) edges, r being its number of filled vertices.

I lies where the first two bits are 00 and I' where they are 11. So they are disjoint and no edge joins them, and 2|∂(I ∪ I')|/2^n = 2 F(x/2). As F(y) = 2 dist(y,Z) + F(2y)/2, we get 2 F(x/2) = 2x + F(x) = g(x). Multiplying by 2^(n-1) gives k + b(k), since 2^(n-1) F(k/2^n) is the boundary of the initial segment of size k, which is b(k) by the edge-isoperimetric theorem.

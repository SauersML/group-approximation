---
rg: 2
id: frankl-ellis-leader-antipodal
kind: claim
title: An antipodal subset of the cube of density x at most one half has total influence at least 2x plus twice the Takagi function at x
---
Statement. Let A be a subset of {-1,1}^n with A = -A and |A| = x 2^n <= 2^(n-1). Among such sets of this size the edge boundary is smallest for the union of an initial segment of the binary order of size |A|/2 and its antipode.

In the normalisation I(A) = 2 |∂A| / 2^n this says I(A) >= g(x) = 2x + F(x), F(x) = sum_{j>=0} 2^(1-j) dist(2^j x, Z). Indeed an initial segment of density t has 2|∂|/2^n = F(t). Two opposite segments of density x/2 <= 1/4 fix the first two bits oppositely, so they are disjoint and no edge joins them, and their total is 2 F(x/2) = 2x + F(x). In integers: |∂A| >= k + b(k) for k = |A|, where b(k) is the smallest edge boundary of a k-subset of the cube.

Source: Ellis and Leader, An isoperimetric inequality for antipodal subsets of the discrete cube, European J. Combin. 70 (2018) 149-154, https://arxiv.org/abs/1609.04270, Theorem 2.

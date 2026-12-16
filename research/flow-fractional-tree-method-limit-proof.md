---
rg: 2
id: flow-fractional-tree-method-limit-proof
kind: route
title: Average the bond condition over the boundaries of all short paths
target: flow-fractional-tree-method-limit
requires: []
---
**1.** Add the condition over the list. Every edge is counted t times, so q·t·p(E) < L·t·m + 2N, and p(E) ≥ n − 1.

**2.** Let G be such a cubic graph; it is simple and connected. Let S be the vertex set of a path with five vertices. A further edge inside S would give a cycle of length at most 5, so S induces the path and |δ(S)| = 15 − 8 = 7.

*δ(S) is a bond.* Suppose G − S is not connected. Its components send 7 edges to S in total, so some component A has |δ(A)| ≤ 3.
- If A has no cycle, it is a tree with a vertices and |δ(A)| = a + 2, so a = 1 and the vertex of A has three neighbours in S. Two of them are at distance at most 2 on the path, which gives a cycle of length at most 4, a contradiction.
- If A has a cycle, then V ∖ A has none, because a cut with at most 3 edges does not separate two cycles. V ∖ A is connected, since every other component of G − S is joined to S. So it is a tree with b vertices and |δ(A)| = b + 2 ≤ 3, so b = 1, but it contains S.

*Counting.* Take the list of boundaries of all these paths. Since the girth is at least 6, walks with 4 edges that never turn straight back are exactly the paths with five vertices, traversed in one direction. There are 3·2³ = 24 of them with a given vertex in a given position, so 12n paths, and each vertex lies on 5·24/2 = 60 of them. Each edge can be in 4 positions and 2 directions with 2³ continuations, so it lies on 64/2 = 32 of them. An edge xy lies in δ(S) exactly when S contains one end only. If S contains both ends, xy is an edge of the path. So xy is covered (60 − 32) + (60 − 32) = 56 times.

With q = 5, L = 3, t = 56, N = 12n, m = 3n/2, part 1 gives 280(n − 1) < 252n + 24n, that is n < 70.

**3.** Let S be the vertex set of a path with nine vertices. A further edge inside S would give a cycle of length at most 9, so S induces the path and |δ(S)| = 27 − 16 = 11.

*δ(S) is a bond.* Otherwise some component A of G − S has |δ(A)| ≤ 5.
- If A has no cycle, it is a tree with a = |δ(A)| − 2 ≤ 3 vertices and at least three edges to S. Two of these edges have ends in S at distance at most 4 on the path (possibly the same vertex), and their ends in A are at distance at most 2. This closes a cycle of length at most 4 + 2 + 2 = 8, a contradiction.
- If A has a cycle, V ∖ A has none and is connected, as in part 2. So it is a tree with b vertices and b + 2 ≤ 5, but it contains the nine vertices of S.

*Counting.* Since the girth is more than 8, walks with 8 edges that never turn straight back are paths. There are 3·2⁷ = 384 with a given vertex in a given position, so 192n paths, and each vertex lies on 9·384/2 = 1728. Each edge lies on 8·2·2⁷/2 = 1024. So every edge is covered 2(1728 − 1024) = 1408 times. If 5p(C) < 35 held for all these bonds, adding up would give 5·1408(n − 1) < 35·192n, that is 7040(n − 1) < 6720n and n < 22. But n ≥ 94 by the remark below.

**4.** Let S be the vertex set of a path with three vertices. The graph is simple and has no triangle, so S induces the path and |δ(S)| = 15 − 4 = 11. G is 4-connected, so G − S is connected and δ(S) is a bond. There are 10n such paths; each vertex lies on 10 as the middle and on 5·4 = 20 as an end; each edge lies on 2·4 = 8. As before every edge is covered (30 − 8) + (30 − 8) = 44 times. With q = 3, L = 1, t = 44, N = 10n, m = 5n/2, part 1 gives 132(n − 1) < 110n + 20n, that is n < 66.

**5.** G is connected, since the empty cut would otherwise have a cycle on both sides. Let S be the vertex set of a path with seven vertices. A further edge inside S would give a cycle of length at most 7, so S induces the path and |δ(S)| = 35 − 12 = 23.

*δ(S) is a bond.* Otherwise some component A of G − S has |δ(A)| ≤ 11.
- If A has no cycle, it is a tree with a vertices and |δ(A)| = 3a + 2 ≤ 11, so a ≤ 3, and at least five edges join it to S. Among five positions on a path of seven vertices two are equal or adjacent. This closes a cycle of length at most 1 + 2 + 2 = 5, a contradiction.
- If A has a cycle, V ∖ A has none and is connected, as in part 2. So it is a tree with b vertices and 3b + 2 ≤ 11, but it contains the seven vertices of S.

*Counting.* Walks with 6 edges that never turn straight back are paths. There are 5·4⁵ = 5120 with a given vertex in a given position, so 2560n paths, and each vertex lies on 7·5120/2 = 17920. Each edge lies on 6·2·4⁵/2 = 6144. So every edge is covered 2(17920 − 6144) = 23552 times. If 3p(C) < 27 held for all these bonds, adding up would give 3·23552(n − 1) < 27·2560n, that is 70656(n − 1) < 69120n and n < 46. But a 5-regular graph of girth at least 8 has at least 1 + 5 + 20 + 80 = 106 vertices within distance 3 of a vertex.

**The remarks.** *Divisibility.* Let D be the incidence matrix of a reference orientation. Let y be a vector with values in {1, …, 4}, give the three copies of e values 0 or 1 so that y_e = 1 + (number of copies with value 1), and let u be 1 − 2(value) on every copy. The outflow of u from S is 3(o − i) − 2(Dy(S) − (o − i)) = 5(o − i) − 2Dy(S), where o and i count the edges leaving and entering S. If Dy ≡ 0 modulo 5 this is divisible by 5. The vectors of the method have outflows in the same class modulo 5. For q = 3 and values 1 and 2 the same computation gives (o − i) − 2(Dy(S) − (o − i)) = 3(o − i) − 2Dy(S).

A cubic graph of girth at least 11 has at least 1 + 3 + 6 + 12 + 24 + 48 = 94 vertices within distance 5 of a vertex. For a cycle with n ≥ 3 vertices and every edge doubled, m = 2n; take p = (n − 1)/(2n) on every edge. A bond consists of two of the double edges, so |C| = 4 and 3p(C) = 6(n − 1)/n < 6 = |C| + 2. ∎

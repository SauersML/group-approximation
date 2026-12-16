---
rg: 2
id: hiding-in-infinite-groups-proof
kind: route
title: The middle of a long path in a spanning tree, duality, and empty orthants in a product of trees
target: hiding-in-infinite-groups
requires: []
---
Distances in G are those of the Cayley graph, so gB(r) is the set of points at distance at most r from g.

## 1. Connected sets

*At most min(n, 2r+1).* As G is infinite, there are geodesics with any number of points. Let A consist of n consecutive points on a geodesic. Two points of A in the same window have distance at most 2r, so they are at most 2r steps apart on the geodesic. So a window sees at most 2r+1 points of A.

*At least min(n, 2r+1).* Let A be connected with n points, and let T be a spanning tree of A. If T contains a path with 2r+1 points, all of them are at distance at most r from the middle one, so one window sees at least 2r+1 points. If not, every path in T has length at most 2r-1 (for r = 0 this case does not occur). A tree in which every path has length at most 2r-1 has a point at distance at most r from all others, the middle of a longest path or one of its two middle points. So one window sees all n points. ∎

## 2. Sets in a big ball

A fractional covering gives weights c(g) >= 0 to the windows such that the windows which contain x have together weight at least 1, for each x in B(R). τ is the least possible sum of all c(g). Only finitely many windows meet B(R), so this is a finite linear programme. Its dual asks for weights w(x) >= 0 on B(R) with the largest sum, such that no window has weight more than 1. Both have the same value τ. Dividing w by its sum gives weights with sum 1 for which the fullest window has weight 1/τ, and no weights do better.

*Lower bound.* The weights w(x) = 1/|B(r)| are allowed in the dual.

*Upper bounds.* A point x of B(R) is at distance at most r from a point of B(R-r), on a geodesic from 1 to x. So the windows with centre in B(R-r) cover B(R). For the second bound give the weight 1/|B(r)| to each window with centre in B(R+r). A point x of B(R) lies in the |B(r)| windows with centre in xB(r), and all these centres are in B(R+r).

*Growth.* If |B(n)| is n^D up to constants for n >= 1, both |B(R)|/|B(r)| and |B(R+r)|/|B(r)| are (R/r)^D up to constants, as R+r <= 2R. If |B(n)| is e^(hn) up to constants, |B(R)|/|B(r)| and |B(R-r)| are both e^(h(R-r)) up to constants. This holds for non-abelian free groups, and for the free product of three groups of order 2: its Cayley graph is the 3-regular tree, so |B(n)| = 3·2^n - 2.

*The lamplighter group.* With suitable generators its Cayley graph is the graph DL(2,2) of Diestel and Leader. Its points are the pairs (x_1,x_2) of points of two 3-regular trees with height functions (each point has one neighbour above it and two below), with h(x_1) + h(x_2) = 0, and one moves up in one tree and down in the other. To reach a point from a given one, one has to go up a steps and down b steps in the first tree, and up c steps and down e steps in the second, on the shortest paths there, with b - a = c - e. Let b >= a and put j = a + e, k = b - a = c - e. Seen in the first tree, one can go up a, then down a + c, then up e. This has the length 2a + c + e = 2j + k. No way is shorter, since each one has to reach the heights a and -c in the first tree and to end at the height -k. So the distance is n = 2j + k, and for given a, b, c, e the number of such points is 2^(b+e) = 2^(j+k) up to a factor of at most 4. For given n and j there are j+1 choices of (a,e), so the number of points at distance n with b >= a is Σ_j (j+1) 2^(n-j), up to a factor of at most 4. This is 2^n up to constants. The case b < a is symmetric. So |B(n)| is 2^n up to constants. The lamplighter group is amenable. ∎

## 3. Products of trees

Write X = T_1 x ... x T_d. A *section* of E is the set of all points of E with some prescribed coordinates (none, some or all). By assumption all sections of E are connected or empty.

**Step 1.** *For subtrees I_j of T_j (closed and connected), the part of E in I_1 x ... x I_d is connected or empty, and so is the same part of each section.* Proof. By induction on the number of coordinates that are restricted to a subtree, for all sections at once. Without restrictions this is the assumption. Let Z be a section with some restricted coordinates, and let one more, x_i, be restricted to I_i. By induction Z is connected or empty, and so is each Z ∩ {x_i = t}, since this is a smaller section with the same restrictions. Suppose that Z ∩ {x_i in I_i} is the union of two disjoint compact non-empty sets A and B. Each Z ∩ {x_i = t} lies in one of them. So the images of A and B in T_i are disjoint, compact and non-empty. Their union is the intersection of the image of Z with I_i. This is the intersection of two subtrees, so it is connected; a contradiction. ∎

A cut point c_i divides T_i into two open *sides*. For a point c = (c_1,...,c_d) of cut points, an *orthant* at c is a product of sides, one of c_i for each i. There are 2^d of them.

**Step 2.** *If E meets all orthants at c, then c is in E.* Proof. Suppose that the part of E with x_1 = c_1, ..., x_k = c_k meets all products of sides in the other coordinates; this is so for k = 0. Take one side in each of the coordinates after k+1. The part has points p and q in these sides which lie on different sides of c_{k+1}. In each coordinate i > k+1 let I_i be the path from p_i to q_i; it stays in the chosen side. By step 1 the points of the part with x_i in I_i for i > k+1 form a connected set. It contains p and q, so it contains a point with x_{k+1} = c_{k+1}. For k = d we get c in E. ∎

**Step 3 (counting).** Let Q_i be the tree whose vertices are the a_i pieces of T_i and whose edges are the a_i - 1 cut points. For an edge e of Q_i, a side of e is one of the two sets of vertices into which e divides Q_i. *Let Y be a set of d-tuples of edges, and choose for each y in Y a product O(y) of sides, one side of y_i for each i. Then the union of the O(y) has at least |Y| elements.*

Proof. d = 1. Let K be the set of vertices of Q_1 that are in no O(y). If K is empty, the union has a_1 > a_1 - 1 >= |Y| elements. If not, K is an intersection of sides, so it is a subtree, with |K| - 1 edges inside. None of these edges is in Y, since one of its two ends would be in O(y). So |Y| <= (a_1 - 1) - (|K| - 1) = a_1 - |K|, the number of elements of the union.

From d-1 to d. For a vertex v of Q_d let Y^v be the set of all y' = (y_1,...,y_{d-1}) for which there is an edge e with (y',e) in Y such that v is in the side of e that was chosen for (y',e). Choose one such e for each y' in Y^v, and give y' the first d-1 sides of O(y',e). By induction the elements of the union with last coordinate v are at least |Y^v| many. For fixed y', the number of v with y' in Y^v is at least the number of e with (y',e) in Y, by the case d = 1. Summing over all v gives at least |Y|. ∎

**Step 4.** Let Y be the set of all points c of cut points that are not in E. It has (a_1 - 1)...(a_d - 1) - V elements. By step 2, for each c in Y there is an orthant that E misses. It consists of the open cells in a set O(c) as in step 3, and of points with a cut point among their coordinates. So by step 3 E misses at least |Y| open cells, and has points in at most a_1...a_d - |Y| = N + V. ∎

*N is attained.* Choose a point z_i in the interior of a piece of T_i, for each i, and let E be the set of all x in X with x_i = z_i for at least one i. If one of the prescribed coordinates of a section is some z_i, the section contains all points of X with the prescribed coordinates. If not, it is a set of the same kind in fewer dimensions. Such a set is connected: a point with x_i = z_i can be moved in it to (z_1,...,z_d), by moving the other coordinates one after the other. E contains no point of cut points. It has points in an open cell exactly if one of its pieces is the one that contains z_i. All other cells are products of one of the a_i - 1 other pieces for each i. So E has points in exactly N open cells. ∎

## 4. Windows in a product of regular trees

Let T be the ball of radius R around a vertex o in a regular tree of degree at least 2, and r < R. The level of a vertex is its distance from o. Let a(R) be the least number of balls of radius r (with centre in the infinite tree) that cover the vertices of T, let p(R) be the largest number of vertices of T with pairwise distance more than 2r, and let a(R) = p(R) = 0 for R < 0.

*Covering, packing and pieces.* We show that p(R) = a(R), and that T can be cut into a(R) pieces at midpoints of edges such that the vertices of each piece lie in a ball of radius r. If 0 <= R <= r, all three numbers are 1. Let R > r, and let s be the number of vertices at level R-r.
- Covering: the balls around these s vertices contain all vertices at levels at least R-2r. So a(R) <= s + a(R-2r-1).
- Pieces: give each vertex at a level above R-r to its ancestor at level R-r. Give each vertex at a level from R-2r to R-r-1 (if it is at least 0) to the same vertex as one of its children. This gives s pieces, which are connected and lie in the s balls. The vertices at levels at most R-2r-1 are the ball of radius R-2r-1, for which we have pieces by induction.
- Packing: choose one vertex at level R below each of the s vertices. Two of them have distance at least 2r+2. Add a packing of the ball of radius R-2r-1; its vertices have distance at least 2r+1 from the chosen ones. So p(R) >= s + p(R-2r-1).

No ball of radius r contains two vertices at distance more than 2r, so p(R) <= a(R). By induction p(R) >= s + a(R-2r-1) >= a(R), so all these numbers are equal; call them a.

*Hiding in T^d.* Give the same weight to the a^d points whose coordinates all belong to a largest packing P. A window sees at most one of them, and a^d windows cover all vertices of T^d; so a^d parts can hide, and not more.

*With connected sections.* Let weights be given to finitely many points of E whose coordinates are vertices. They lie in open cells, and each open cell lies in a window as far as its vertices are concerned. By part 3 at most N = a^d - (a-1)^d of these cells have points of E, if E contains no point of cut points. So some window has at least the part 1/N of the weight. This is attained: take z_1 = ... = z_d in P, the set E from the end of Section 3, and the same weight on the points of P^d that have at least one coordinate equal to z_1. There are N of them, and a window sees at most one. ∎

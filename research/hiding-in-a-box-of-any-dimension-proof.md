---
rg: 2
id: hiding-in-a-box-of-any-dimension-proof
kind: route
title: A point outside the shape has an empty orthant, and the empty orthants fill at least (m-1)^d cells
target: hiding-in-a-box-of-any-dimension
requires: []
---
Notation as on the claim page. An *orthant* at a point c is given by signs σ in {-,+}^d: the open set of all x with x_j < c_j where σ_j = - and x_j > c_j where σ_j = +. A *flat* is given by fixing some of the coordinates (none, some or all).

## 1. A point outside E has an empty orthant

**Lemma 1.** Let E have (F). Then E ∩ Φ ∩ {x : x_j in I_j for j in J} is connected or empty, for every flat Φ, every set J of coordinates and all closed intervals I_j.

Proof. By induction on the size of J; J = ∅ is (F). Let i be in J, and let X be the set in question without the condition on x_i. By induction X is connected, and so is every set X ∩ {x_i = t}, since this only replaces Φ by a smaller flat. Suppose X ∩ {x_i in I_i} is the union of two disjoint non-empty compact sets A and B. Each set X ∩ {x_i = t} with t in I_i lies in A or in B. So the images of A and B under x_i are disjoint, compact and not empty. Their union is the intersection of two intervals, the image of X and I_i, so it is an interval; a contradiction. ∎

**Lemma 2.** Let E have (F). If E meets all 2^d orthants at c, then c is in E.

Proof. Let Φ_k be the flat x_1 = c_1, ..., x_k = c_k. We show by induction on k that E ∩ Φ_k meets all orthants at c in the remaining coordinates; k = d is the claim. Let signs for the coordinates after k+1 be given. By induction E ∩ Φ_k has points p and q with these signs, one with x_{k+1} < c_{k+1} and one with x_{k+1} > c_{k+1}. Take closed intervals for the coordinates after k+1 which contain those of p and q and stay on the prescribed side of c. By Lemma 1 the part of E ∩ Φ_k in them is connected. It contains p and q, so also a point with x_{k+1} = c_{k+1}. ∎

## 2. Many points outside E make a large empty part

For 0 < s <= m, a in [0,m-s]^d and signs σ let

    O(a,σ) = { x in [0,m]^d : x_j < a_j if σ_j = -,  x_j > a_j + s if σ_j = + },

the part of the box beyond the corner σ of the cube a + [0,s]^d.

**Lemma 3.** For each σ let Y_σ be a countable union of compact subsets of [0,m-s]^d. Let Y be the union of the Y_σ and M the union of all O(a,σ) with a in Y_σ. Then |M| >= |Y|.

Proof. *d = 1.* Let A be the supremum of Y_- (A = 0 if it is empty) and B the infimum of Y_+ (B = m-s if it is empty). Then M = [0,A) ∪ (B+s,m], and Y lies in [0,A] ∪ [B,m-s]. If A > B+s, then M is the whole of [0,m]. Otherwise |M| = A + (m-s-B) >= |Y|.

*From d-1 to d.* Write a = (a',b) and σ = (σ',τ) with the last coordinate b and the last sign τ. For x in [0,m] let Y^x_{σ'} be the set of all a' for which there is a b with

    (a',b) in Y_(σ',-) and x < b,   or   (a',b) in Y_(σ',+) and x > b+s.

These are again countable unions of compact sets. Let Y^x be their union over σ'. If a' is in Y^x_{σ'} and x' in O(a',σ'), then (x',x) is in M. So by induction the layer of M at the height x has at least the (d-1)-dimensional volume of Y^x. For fixed a', the set of all x with a' in Y^x is the set M of the case d = 1 that belongs to the b with (a',b) in Y. So its length is at least the length of { b : (a',b) in Y }. Integrating over x and over a' gives |M| >= ∫ |Y^x| dx >= |Y|. (All sets here are countable unions of compact sets, so Fubini may be used.) ∎

## 3. Parts 1 and 3

**Part 1.** Let Z be the set of the inner lattice points that are not in E; it has (m-1)^d - V elements. By Lemma 2 each z in Z has signs σ(z) such that E misses the orthant σ(z) at z. Let M0 be the union of these orthants, inside the box. Up to volume 0 it is a union of n0 unit cells of the grid, and E has no volume in them. The other m^d - n0 cells are windows, so |E| <= (m^d - n0) ω(E). It remains to show n0 >= |Z|.

Use Lemma 3 with s = 1. For z in Z let all a in the unit cube z - (1,...,1) + [0,1]^d belong to Y_σ(z). Then |Y| = |Z|. As a_j <= z_j <= a_j + 1, the set O(a,σ(z)) lies in the orthant σ(z) at z. So M is a part of M0, and n0 = |M0| >= |M| >= |Y| = |Z|. ∎

**Part 3.** Let ω(E) < 1 and r < s <= 1, so s^d > ω(E). For a in [0,m-s]^d the cube a + [0,s]^d lies in a window. So E does not contain its whole interior; let z be a point of the interior that is not in E. By Lemma 2 E misses an orthant σ at z, and O(a,σ) is a part of it. So if Y_σ is the set of all a in [0,m-s]^d for which E misses O(a,σ), then these sets together are [0,m-s]^d. They are compact: if a is a limit of points a^n and E has a point x in O(a,σ), then x is in O(a^n,σ) for large n. By Lemma 3 E misses a set of volume at least (m-s)^d. Now let s tend to r.

*N cannot be made smaller.* For θ < 1 let E be the set of all x in the box with x_j <= θ for at least one j. If a flat fixes a coordinate at a value <= θ, it meets E in all points that it has in the box. Otherwise its section is a set of the same kind in fewer dimensions. Such a set is connected: a point with x_j <= θ can be moved in it to the corner 0, by first moving the other coordinates to 0 and then x_j. So E has (F). No window lies in E, as each contains a point with all coordinates >= 1. So ω(E) < 1, and |E| = m^d - (m-θ)^d tends to N for θ -> 1. ∎

## 4. Equal copies far enough from each other

**Lemma 4.** Let p_1,...,p_n be points such that any two of them differ by at least 1 in some coordinate, and let K be compact. If the sets p_i + K have no volume in common, then no window sees more than |K| of their union.

Proof. The window W sees the sum of |W ∩ (p_i + K)|, which is the integral over u in K of the number of i with p_i + u in W. For almost all u none of the points p_i + u is on the boundary of W, and two points in the interior of W differ by less than 1 in every coordinate. So this number is at most 1. ∎

## 5. Part 2: N lumps on a surface

*The points.* Let ε run through the N points of {0,...,m-1}^d with at least one coordinate 0. Let |ε| be the sum of the coordinates, k the number of zeros among them, and

    v_j(ε) = ε_j if ε_j >= 1,   v_j(ε) = -|ε|/k if ε_j = 0.

So v_1 + ... + v_d = 0. Fix 0 < h < 1/2. Let f : [0,m] -> R be continuous and strictly increasing, with these properties for some small r > 0: f(x) = x-h for x >= h-r; each of the finitely many numbers -|ε|/k is a value f(z) with 0 < z <= h; and f(x) - x is constant for |x-z| <= r, for each of these z. Let p_ε be the point with f(p_ε,j) = v_j(ε). Its coordinates are ε_j + h where ε_j >= 1, and at most h where ε_j = 0.

If ε and ε' are different, say ε_j > ε'_j, then p_ε,j = ε_j + h and p_ε',j <= ε'_j + h, so the two points differ by at least 1 in this coordinate.

*The surface.* Let F(x) = f(x_1) + ... + f(x_d) and S = { x in the box : F(x) = 0 }. S contains all p_ε, has volume 0 and meets every line parallel to an axis in at most one point. In the coordinates u_j = f(x_j), S and its sections by flats are the solutions of one linear equation in a box, so they are convex, and hence connected.

*The lumps.* Let ‖u‖ = max( |u_1|, ..., |u_{d-1}|, |u_d|/(d-1) ), take a small ρ > 0 and put

    φ(u) = max(0, (ρ - ‖u‖)/2),   K = { u : ‖u‖ <= ρ, |u_1 + ... + u_d| <= φ(u) }.

If ρ is small enough, then for ‖u‖ <= ρ all p_ε + u lie in the box and F(p_ε + u) = u_1 + ... + u_d. Let Φ(x) be the sum of all φ(x - p_ε); at most one term is not 0. Let

    E = { x in the box : |F(x)| <= Φ(x) }.

This is S together with the N lumps p_ε + K.

*E has (F).* Let x be a point of E in a flat which is not a single point, and let F(x) ≠ 0. Then x = p_ε + u with ‖u‖ < ρ. Move a free coordinate of x by the amount |F(x)| <= (ρ - ‖u‖)/2, in the direction in which |F| falls. On the way ‖u‖ grows by at most as much as the coordinate moves, so F keeps the form above. |F| falls by the length of the way, and Φ falls by at most half of it. So x stays in E, and it ends on S. As the section of S is connected, the section of E is connected too.

*The number.* The lumps are disjoint and |K| > 0. By Lemma 4 ω(E) <= |K|, and a window around one lump sees |K|. So ω(E) = |K| and |E| = N ω(E). As ρ is arbitrary, E is as small as one likes.

*No inner lattice point.* If all coordinates of x are at least 1, then F(x) > 0, so x is not on S. It is not in a lump p_ε + K either, because there a coordinate with ε_j = 0 is smaller than 1. ∎

## 6. Part 4: the last lump on a thread

Let m = 2 and d >= 3. Take h < 1/4, f, S and the N = 2^d - 1 points p_ε from Section 5. For ε with k zeros we have v_j = 1 or v_j = -(d-k)/k.

*The point s0.* Choose different numbers η_1,...,η_d with sum 0 and |η_j| < r, and let s0 = (h+η_1, ..., h+η_d). As f(h+η_j) = η_j, it is on S. For each ε let A_ε be the curve on S from s0 to p_ε which is a segment in the coordinates f(x_j):

    f(x_j) = η_j + t (v_j(ε) - η_j),   0 <= t <= 1.

*The thread.* Let λ = 1 + 3r and T = { s0 + τ(1,...,1) : 0 <= τ <= λ }.

*The last lump.* The point u* = (-ρ, ..., -ρ, (d-1)ρ) is in K: its coordinates have the sum 0 and ‖u*‖ = ρ. Let p* = s0 + λ(1,...,1) - u*. So the thread ends in the point p* + u* of the lump p* + K. All coordinates of points of this lump are larger than 1 + h + r, if ρ is small enough, and smaller than 2, if r is small enough.

Let E be the union of all A_ε, all p_ε + K, the thread T and p* + K. It is compact, and it is connected because K is connected (even convex, see (b)).

*The number.* A coordinate with ε_j = 0 is at most h in p_ε and more than 1+h in p*. So any two of the 2^d points p_ε, p* differ by at least 1 in some coordinate. The curves have volume 0. As before, ω(E) = |K| and |E| = 2^d ω(E).

*Lines.* Let E0 be the union of the A_ε and the p_ε + K. Let g be a line parallel to an axis.

(a) *g meets E0 in an interval.* The set S ∪ (all p_ε + K) meets g in an interval G by Section 5. If G is one point, there is nothing to show. If not, all points of G but at most one are in lumps, because S meets g at most once. The lumps are closed and disjoint, so G lies in one lump, and in E0.

(b) *g meets T ∪ (p* + K) in an interval.* T meets g at most once. K is convex, as it is the set of all u with |u_1 + ... + u_d| + ‖u‖/2 <= ρ/2, so it meets every line in an interval. A point of T other than its end is p* + u* - τ(1,...,1) with τ > 0. Its first d-1 >= 2 coordinates are smaller than those of all points of p* + K. A line g changes only one coordinate, so it does not meet both.

(c) *g does not meet both E0 and T ∪ (p* + K), except that it may meet T ∪ (p* + K) in s0 alone.* As s0 is in E0, g then meets E in the same set as E0. Suppose that x in E0 and y in T ∪ (p* + K), y ≠ s0, agree in at least d-1 coordinates. So they agree in at least two coordinates j and l.
- Let y be in p* + K. Then x_j > 1+h+r. But on the curves all coordinates are at most 1+h, and in the lumps p_ε + K at most 1+h+(d-1)ρ. This is a contradiction for small ρ.
- Let y = s0 + τ(1,...,1) with τ > 0, and x in p_ε + K. Then p_ε,j and p_ε,l differ from y_j and y_l by at most (d-1)ρ, and y_j - y_l = η_j - η_l. If p_ε,j = p_ε,l, then |η_j - η_l| <= 2(d-1)ρ, which is false for small ρ. If not, then one of them is 1+h and the other at most h, and |η_j - η_l| >= 1 - 2(d-1)ρ, which is false too.
- Let y = s0 + τ(1,...,1) with τ > 0, and x in A_ε. As y_j > h-r, we have f(x_j) = f(y_j) = η_j + τ, and the same for l. So t(v_j - η_j) = τ = t(v_l - η_l), hence t > 0 and v_j - η_j = v_l - η_l. If v_j = v_l, this contradicts η_j ≠ η_l. If not, then one of them is 1 and the other at most 0, and |η_j - η_l| >= 1, a contradiction.

So g meets E in an interval or not at all, and E has (L). ∎

Where d >= 3 is used: two points on a line parallel to an axis agree in d-1 coordinates. In the plane this is one coordinate only, and (b) and (c) fail.

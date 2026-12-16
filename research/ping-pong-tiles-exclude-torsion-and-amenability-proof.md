---
rg: 2
id: ping-pong-tiles-exclude-torsion-and-amenability-proof
kind: route
title: Follow the labels around a closed path, and count children in the forest
target: ping-pong-tiles-exclude-torsion-and-amenability
requires: [ping-pong-tile-lemma]
---
We use the notation of the lemma: G acts on Y, T = F ∪ {z_1, …, z_k} with k ≥ 2, z_iK_i ⊂ W_i, and for t in T with t ≠ z_i the set t⁻¹W_i is the piece with label (t, i). Every piece lies in some K_j, and no K_j lies in a piece; in particular no K_j is empty, so W_i ⊃ z_iK_i and all pieces are nonempty. Since F is not empty, |T| ≥ 3.

From the proof of the lemma we use the following. There is a function κ : Y → {1, …, k}, constant on each piece, with q in K_{κ(q)} for all q (it is called i there). Fix y in Y and put q(x) = x⁻¹y for x in G. With i = κ(q(x)), the *children* of x are the |T| − 1 elements xz_i⁻¹t with t in T, t ≠ z_i, and (t, i) is the *label* of this child. The child x' = xz_i⁻¹t satisfies: q(x') lies in the piece with label (t, i). Every element is a child of at most one element, its label as a child is determined by it, and no element is its own descendant.

**Nonamenable.** All children of x lie in xE for the finite set E = {z_i⁻¹t : t ≠ z_i}. Every x has at least two children, and different elements have disjoint sets of children. So for every finite subset A of G the set AE has at least 2|A| elements. In an amenable group there is a finite A ≠ ∅ with |AE| < 2|A|. So G is not amenable.

**Free subsemigroup.** For i in {1, …, k} and t ≠ z_i let j(t, i) be the constant value of κ on the piece with label (t, i). Consider the directed graph on {1, …, k} with one edge from i to j(t, i) for each label (t, i). From each vertex there are at least two edges. Some strongly connected component has no edges that leave it. Let i be a vertex in it. Two different edges start at i, with labels (t, i) and (t', i), and from their ends there are directed paths back to i. This gives two closed paths a and b at i, with different first edges.

We may choose y in K_i such that κ(y) = i: take y in a piece whose label is the last edge of a. For a path e_1, …, e_m of edges that starts at i, with e_l = (t_l, i_l), define elements x_0 = 1 and x_l = x_{l−1}z_{i_l}⁻¹t_l. By induction κ(q(x_{l−1})) = i_l, so x_l is the child of x_{l−1} with label e_l. *Different paths from i end at different elements.* Suppose that the paths e_1, …, e_m and e'_1, …, e'_{m'} with m ≤ m' end at the same element. An element determines its parent and its label as a child. So going back m steps we find that the last m edges agree, and that x_0 = 1 is equal to x'_{m'−m}. Since no element is its own descendant, m' = m, and the paths are equal.

Let g_a = x_m for the path a, and g_b similarly for b. For a closed path c at i followed by a path d from i the end is g_c·(end of d), since the elements x_l are products of the factors z_{i_l}⁻¹t_l. Words in a and b are paths from i, and different words are different paths, since a and b start with different edges. So different words in g_a and g_b are different elements of G. So g_a and g_b generate a free subsemigroup of rank two, and g_a has infinite order. ∎

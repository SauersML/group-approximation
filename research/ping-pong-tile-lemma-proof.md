---
rg: 2
id: ping-pong-tile-lemma-proof
kind: route
title: The pieces recover the translate from any of its non-root elements, so the translates form a forest without cycles
target: ping-pong-tile-lemma
requires: []
---
**The forest.** Fix y in Y and put q(x) = x⁻¹y for x in G. By (1) and (3) we can choose a function i : Y → {1, …, k} such that q lies in K_{i(q)} for every q in Y, and such that i is constant on each piece. (By (2) two pieces with different labels are disjoint: if the first entries differ this is assumed, and t⁻¹W_i ∩ t⁻¹W_j = ∅ for i ≠ j. So we may choose the value of i on each piece separately, by (3), and then on the remaining points, by (1).)

For x in G let i = i(q(x)) and c(x) = xz_i⁻¹. The translate c(x)T contains x = c(x)z_i. Call x the *root* of the translate c(x)T, and call the elements c(x)t, with t in T and t ≠ z_i, the *children* of x. For a child x' = c(x)t we have

(∗) q(x') = t⁻¹z_iq(x), which lies in t⁻¹z_iK_i ⊂ t⁻¹W_i, the piece with label (t, i).

*Every x' in G is a child of at most one x.* Since pieces with different labels are disjoint, q(x') determines the label (t, i). Then c(x) = x't⁻¹ and x = x't⁻¹z_i. If x' is a child of x, write x = π(x'). So π is a partial map from G to G.

**No cycles.** Suppose that x_0, x_1, …, x_m = x_0 with m ≥ 1 and each x_l is a child of x_{l−1}. Let (t_l, i_l) be the label with x_l = x_{l−1}z_{i_l}⁻¹t_l, and g_l = t_l⁻¹z_{i_l}. Then x_l = x_{l−1}g_l⁻¹, so g_m⋯g_1 = 1. By (∗) g_l maps K_{i_l} into the piece P_l with label (t_l, i_l), and q(x_l) lies in P_l. For l < m the index i_{l+1} is i(q(x_l)), the constant value of the function i on P_l, so P_l ⊂ K_{i_{l+1}}. Hence the identity g_m⋯g_1 maps K_{i_1} into P_m, that is, K_{i_1} ⊂ P_m. This contradicts (3).

**The tiling.** We look for a set R ⊂ G such that for every x in G

(∗∗) x lies in R if and only if π(x) is not defined or π(x) does not lie in R.

Call x and x' equivalent if π^a(x) = π^b(x') for some a, b ≥ 0 for which both sides are defined. In each class choose a base element x_0: if the class contains an element on which π is not defined (there is at most one), take this one, otherwise take any. For x in the class with π^a(x) = π^b(x_0) let x be in R exactly when a − b is even. This depends only on x: two different values of a − b would give π^p(x_0) = π^q(x_0) with p < q, a cycle. And (∗∗) holds, since passing from x to π(x) lowers a − b by one.

*G is the disjoint union of the translates c(x)T with x in R.* Let x' be in G. A translate c(x)T with x in R contains x' only if x = x' or x = π(x'). If x' lies in R, then c(x')T contains x', and π(x'), if defined, does not lie in R. If x' does not lie in R, then π(x') is defined and lies in R, and c(π(x'))T contains x'. So in both cases there is exactly one x in R with x' in c(x)T. ∎

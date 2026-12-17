---
rg: 2
id: hiding-in-infinite-groups
kind: claim
title: Connected sets hide equally well in every infinite group - of n connected points the fullest ball of radius r sees exactly min(n, 2r+1) at best; in a product of trees, a set with connected sections that avoids all points of cut points hides only a^d - (a-1)^d parts instead of a^d
artifacts: []
---
Let G be an infinite group with a finite symmetric set of generators, and let B(r) be the ball of radius r around 1. The windows are the balls gB(r). How well can a finite set A hide, that is, how few of its points does the fullest window see? We asked whether this number tells groups apart: does it see growth, amenability, or the number of ends?

**The answer.** Not for connected sets. For sets in a big ball it sees, up to constants, only growth, in the two usual cases of growth. These two parts are simple. Something less obvious appears for products of trees.

If nothing is asked of A, the question is empty: n points at pairwise distance more than 2r are seen one at a time, in every infinite group.

**Theorem.**
1. *Connected sets.* Let A run through the sets of n points that are connected in the Cayley graph. The least possible number of points in the fullest window is exactly min(n, 2r+1), for every infinite G and every finite symmetric set of generators.
2. *Sets in a big ball.* Let r <= R, and let weights with sum 1 be given to the points of B(R). The least possible weight of the fullest window is 1/τ, where τ is the fractional covering number of B(R) by windows. It satisfies

       |B(R)| / |B(r)|  <=  τ  <=  min( |B(R-r)|, |B(R+r)| / |B(r)| ).

   So τ is (R/r)^D up to constants for polynomial growth of degree D (r >= 1), and e^(h(R-r)) up to constants if |B(n)| is e^(hn) up to constants. The second case contains two groups with the same h = log 2: the free product of three groups of order 2, whose Cayley graph is the 3-regular tree, and the lamplighter group with suitable generators. The first is not amenable and has infinitely many ends; the second is amenable and has one end (known). So, up to constants, this number sees neither amenability nor the number of ends.

   For a set A in B(R) with all its points of equal weight, the fullest window sees at least the part 1/τ of A, and for A = B(R) at most |B(r)|/|B(R)|, which is the same up to constants in both cases of growth.
3. *Products of trees.* Let T_1,...,T_d be finite trees, and cut T_i at a_i - 1 different points inside edges into a_i closed pieces. Let E be a compact connected subset of T_1 x ... x T_d such that, for each choice of some coordinates, the set of all points of E with these coordinates is connected or empty. If no point (c_1,...,c_d) of cut points lies in E, then E has points in at most

       N = a_1 a_2 ... a_d - (a_1 - 1)(a_2 - 1) ... (a_d - 1)

   of the open cells (products of open pieces). If V such points lie in E, the number is at most N + V. The number N is attained.

*What part 3 says about windows.* Let T be the ball of radius R in a regular tree, for example in the Cayley graph of a free group, and let a be the least number of balls of radius r that cover its vertices. T can be cut at the midpoints of a - 1 edges into a pieces such that the vertices of each piece lie in a ball of radius r; fix such a cut. The windows in T^d are the products of d balls of radius r. We say that k parts can hide in a set if there are weights on its vertices, with sum 1, for which no window has more than 1/k. Then a^d parts can hide in T^d. In a set with connected sections, only a^d - (a-1)^d parts can hide, if it contains no point of cut points; this number is attained. For intervals this is part 1 of hiding-in-a-box-of-any-dimension.

## What does see the group

Instead of connected sets one can take walls: sets that cut the group into two deep parts. How few points of a wall does the fullest ball of radius r see, as a function of r? This number depends strongly on the group. It is not a new question: O. Bensaid, A. Genevois and R. Tessera study it as *coarse separation* (arXiv 2401.18025 for wreath products, 2603.17852 for hyperbolic groups, 2603.24706 for right-angled Artin groups; excerpts only).

Related work. Part 1 and part 2 are simple, and part 2 is linear programming duality together with two standard coverings; we give the proofs because we found the statements nowhere in this form (three web searches on 2026-12-16, excerpts only).

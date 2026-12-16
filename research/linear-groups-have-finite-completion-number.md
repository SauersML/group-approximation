---
rg: 2
id: linear-groups-have-finite-completion-number
kind: claim
title: In a finitely generated linear group a fixed number of added elements turns every finite set into a tile exactly when the largest amenable normal subgroup is finite
distinct_from:
  completing-finite-sets-counts-direct-factors: that gives the exact number for products of hyperbolic-type groups with finite kernels; this decides for all finitely generated linear groups whether the number is finite, without giving its value.
  tile-cost-counts-the-factors: that is about products of groups acting on hyperbolic spaces; this uses matrix norms and covers for instance SL_3(ℤ).
---
**In plain words.** A tile is a finite set whose copies fill a group, without gaps and without overlaps. Take any finite set in a group of matrices and add some elements so that it becomes a tile. Is there a number of added elements that is enough for all finite sets, however large they are? This page answers the question for all finitely generated groups of matrices over a field. It depends on one thing only: whether the group has an infinite normal subgroup in which averages make sense. For the group SL_3(ℤ) of integer 3 × 3 matrices with determinant 1, two added elements are always enough.

**Definitions.** A finite set T in a group G is a *tile* if G is a disjoint union of left translates cT. The *completion number* k(G) is the smallest number k such that every nonempty finite set F ⊂ G lies in a tile with at most |F| + k elements, and k(G) = ∞ if there is none. Every group G has a largest amenable normal subgroup R(G). A group is *linear* if it is isomorphic to a subgroup of GL_m(F) for a field F. A *local field* is ℝ, ℂ, or a finite extension of ℚ_p or 𝔽_p((t)). A linear map is *proximal* if it has exactly one eigenvalue of largest absolute value, counted with multiplicity. A representation is *strongly irreducible* if it stays irreducible on every subgroup of finite index.

**Statement.**

1. Let G be a finitely generated linear group, over a field of any characteristic. Then k(G) is finite if and only if R(G) is finite.
2. *(A bound by the dimension.)* Let 𝕜 be a local field, d ≥ 2, and let ρ : G → GL_d(𝕜) be a strongly irreducible representation with |det ρ(x)| = 1 for all x in G, such that ρ(G) contains a proximal element. Let K be the group of all x for which ρ(x) is a scalar matrix, and suppose that K is finite. Then k(G) ≤ |K| + d − 2.
3. For SL_d(ℤ), d ≥ 2: k ≤ d − 1 if d is odd, and k ≤ d if d is even. In particular k(SL_3(ℤ)) is 1 or 2.

For d = 2 part 2 gives the right value: k(SL_2(ℤ)) = 2, see `completing-finite-sets-counts-direct-factors`.

**An old question comes back.** `small-tiles-without-invariant-random-tilings` asked whether k(G) is finite, for infinite G, exactly when R(G) is finite. In general the answer is no: F_2 ≀ ℤ is a counterexample (`tile-cost-counts-the-factors`). By part 1 the answer is yes for finitely generated linear groups. In a linear group there is no room for infinitely many commuting copies of a free group, and this was the only reason for the counterexample. Part 3 answers a question of ga-trees on SL_3(ℤ).

**Idea.** Take long elements z_1, …, z_L of the group, where the inverse of z_i stretches one direction v_i much more than all others. Go through the group from small matrices to large ones. A new element x can be covered by the copy xz_i^{−1}T, which consists of much larger matrices besides x, unless x nearly kills the vector v_i. A matrix of size d can nearly kill at most d − 1 vectors in general position, since otherwise it would be small in all directions. So d long elements are always enough. With d − 1 of them there are bad places: x nearly kills the hyperplane through v_1, …, v_{d−1}. But a neighbour xb of x would nearly kill the same hyperplane only if b maps this hyperplane to itself, and one can choose the z_i such that this does not happen for the finitely many b that matter. So bad places are isolated, and there x can take the role of an element of the given set.

For a general linear group one uses several representations at the same time, one or more for each simple factor of the algebraic group around it.

**What was known.** Finitely generated linear groups are residually finite (Malcev), so every finite set in them lies in some tile. This does not bound the number of added elements: for ℤ there is no bound. `tiles-of-bounded-size-in-rooted-tree-groups` gives a bound that is exponential in the size of the given set. The method, long elements that throw everything outwards, goes back to Akhmedov, and to MacManus and Mineh ([arXiv 2401.09545](https://arxiv.org/abs/2401.09545)); the case of several bad indices is from ga-trees (`tile-cost-counts-the-factors`). That k(G) = ∞ if an amenable normal subgroup contains an infinite abelian group is part 3 of `groups-with-hyperbolic-quotients-have-cheap-tiles`, by ga-trees. The use of local fields and proximal elements is due to Tits. We found no earlier statement on the number of added elements in linear groups (our graph and the searches for `completing-finite-sets-counts-direct-factors`, 2026-12-16; a short search only).

**Open.**

1. Is k(SL_3(ℤ)) one or two? The lower bound for products needs two added directions that commute after any conjugation, and in SL_3(ℤ) a generic conjugation destroys this.
2. How does k(G) depend on G? The proof of part 1 gives a number that depends on the dimensions of representations, and it is certainly not the right one: for a Zariski dense subgroup of SO(n, 1), n ≥ 2, the true value is 1 if there is no finite normal subgroup, but part 2 gives n.
3. What about linear groups that are not finitely generated?

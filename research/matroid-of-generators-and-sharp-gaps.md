---
rg: 2
id: matroid-of-generators-and-sharp-gaps
kind: claim
title: "The generators of a torsion-free group with the Atiyah property carry a matroid of rank b+1 whose independent sets are bases of free groups and whose separations are exactly the free splittings along the generating set; so growth rates jump from 1+2b to at least b+sqrt(b^2+6b+1), a value that only the free group of rank b+1 reaches, and the isoperimetric constant jumps from 2b to 2b+1 unless the group is A * F_b with b(A) = 0"
distinct_from:
  enrichment-rate-betti-number-and-trees: that page says for which single generating sets the growth rate is 1+2b; this page gives the next possible value, for all generating sets together.
  one-step-equality-bridges-and-amenable-islands: that page says for which single generating sets the isoperimetric constant is 2b, and asks about the infimum over all of them; this page answers the question for torsion-free groups with the Atiyah property and b ≥ 1, up to the case b = 0.
  growth-rates-jump-also-with-torsion: that page allows torsion, has only a bound for growth, and this bound is far from sharp.
---

Vectors can be independent or not, and the rules for this (a *matroid*) are the same for the generators of many groups. "Independent" then implies: free. (The converse is false: in `(F_2 × Z) * Z` two free generators of `F_2` are dependent, because `F_2 × Z` has first L2-Betti number 0.) This page uses the rules to find the first gap in the possible growth rates and isoperimetric constants of a group.

**Setting.** Let `G` be a finitely generated torsion-free group that satisfies the strong Atiyah conjecture, `b` its first L2-Betti number, and `b ≥ 1`. Then `b` is an integer. The conjecture is known for large classes, for example for all locally indicable groups (Jaikin-Zapirain and López-Álvarez), so for torsion-free one-relator groups, surface groups and limit groups. Let `S` be a finite symmetric generating set without 1, and let `X` contain one element of each pair `{x, x⁻¹} ⊂ S`. Let `Y` be the Cayley graph.

By Linnell, `ZG` lies in a skew field `D` of operators affiliated with the von Neumann algebra of `G`. A *cocycle* is a map `c : G → D` with `c(gh) = c(g) + g·c(h)`. For `A ⊂ X` let the *rank* `r(A)` be the dimension over `D` of the space of all families `(c(x))_{x ∈ A}`. So `A` is *independent*, `r(A) = |A|`, if the values of a cocycle on `A` can be prescribed freely.

**Theorem 1 (the matroid).** `r` is the rank function of a matroid on `X` without loops, and `r(X) = b + 1`.

1. *Independent sets are bases of free groups.*
2. *Let `X` be the disjoint union of nonempty sets `X_1` and `X_2`. Then `r(X) = r(X_1) + r(X_2)` if and only if `G` is the free product of the subgroups `⟨X_1⟩` and `⟨X_2⟩`.*

So the connected components of the matroid are the finest free splitting of `G` that one can see in `S`. If `G` is not a free product, for example if `G` has one end, then the matroid is connected for every generating set.

**Theorem 2 (growth).** Let `v(G,S)` be the growth rate. Either `Y` is a tree and `v(G,S) = 1 + 2b`, or

`v(G,S) ≥ b + √(b² + 6b + 1)`.

Equality holds here if and only if `G` is free with a basis `a_1, ..., a_{b+1}` and `X`, up to inverses, consists of `a_1, a_1², a_2, ..., a_{b+1}`.

So among all these groups with the same `b` the free group has not only the smallest growth rate, but also the smallest second one, and it is the only group that has it. For `b = 1` the two values are `3` and `1 + 2√2 = 3.828...`.

**Theorem 3 (ways out).** Let `h_S(G)` be the infimum of the number of edges that leave `K`, divided by `|K|`, over all finite nonempty `K ⊂ G`. At least one of the following holds.

1. `h_S(G) ≥ 2b + 1`.
2. `G = A * F`, where `F` is free with a basis `y_1, ..., y_b`, `A` is nontrivial with first L2-Betti number 0, and `S` consists of the `y_i`, their inverses and a generating set `S_A` of `A`. Then `h_S(G) = 2b + inf_P (|∂P| - 2)/|P|`, where `P` runs over the finite nonempty subsets of `A` and `|∂P|` is the number of edges of `S_A` that leave `P`.

*The number `2b + 1` is sharp for every `b`:* the free group of rank `b + 1` reaches it with the generators `a_1, a_2, a_1a_2, a_3, ..., a_{b+1}`, which are not as in 2.

**Corollary 1.** Let `h(G)` be the infimum of `h_S(G)` over all `S`. Then `h(G) = 2b` if and only if `G ≅ A * F_b`, where `A` is nontrivial, has first L2-Betti number 0, and `h(A) = 0`.

**Corollary 2 (one end).** If `G` is not a free product of two nontrivial groups, then `h(G) ≥ 2b + 2 - 2/(b+1)`. For the fundamental group of a closed orientable surface of genus `g ≥ 2` this means

`4g - 2 - 2/(2g-1) ≤ h(G) ≤ 4√(g(g-1))`,

where the upper bound comes from the standard generators. For `g = 2` the two numbers are 5.33 and 5.66. (Lyons, Pichot and Vassout give `h(G) ≥ 4g - 4`.)

This answers, for these groups, the open question of the page on islands and bridges: no group with one end reaches `h(G) = 2b`, not even in the limit.

**Why it is so.** Suppose that the values of a cocycle can be chosen on `X_1` and on `X_2` separately. Take the cocycle that is `g - 1` on `⟨X_1⟩` and `0` on `⟨X_2⟩`. Walk along a shortest word that mixes both groups and comes back to 1. The value of the cocycle on this word is the sum of the differences (place after) - (place before) over all steps in `⟨X_1⟩`, and it must be 0. So the place before one of these steps is also the place after another one. The walk has met itself, so there is a shorter word of the same kind. This is a contradiction, so there is no such word.

For Theorem 3 we use many independent sets at once. The edges of an independent set form a forest, so there are fewer than `|K|` of them inside `K`. By a theorem of Edmonds one can choose the independent sets at random such that every generator is chosen equally often, and as often as the ranks permit. The rest is a count. For Theorem 2 it is enough to look at a maximal independent set and one more generator. There is exactly one circuit in it, everything else splits off, and circuits were studied by Fujiwara, Kim and Tanaka under the name *Magnus markings*.

**What is known.** The inequalities `v ≥ 1 + 2b` and `h_S ≥ 2b` are due to Lyons, Pichot and Vassout (arXiv:0711.0393, and a note added in the published version). For torsion-free groups as here, `v ≥ 1 + 2b` is also Corollary 4.8 of Peterson and Thom (arXiv:0708.4327). Part 1 of Theorem 1 is in substance their Freiheitssatz (Corollary 4.7); they work with the same cocycles. Part 2 for a set `X_2` with one element is their Lemma 4.3; see also Kielak and Linton (arXiv:2302.11500, Lemma 3.2). For two arbitrary parts the main argument is theirs too: the proof of their Theorem 4.1 (iii) shows that two subgroups generate their free product if a cocycle vanishes on the first and is `(g-1)ξ` with `ξ ≠ 0` on the second. What we add is that additivity of the rank gives such a cocycle.

Theorem 2 for free groups, with the case of equality, and the estimate for circuits in all groups are due to Fujiwara, Kim and Tanaka (arXiv:2607.17444; they say that Nyberg Brodda found the second value for rank 2 independently). Their estimate for circuits averages over the forests that belong to the subsets with one generator left out. Theorem 3 extends this idea to all matroids with Edmonds' theorem. For circuits their estimate has the same constant as Corollary 2, and it holds even for neighbours in the place of edges. For surface groups they prove `v > 4g - 1 - 2/(2g-1)`, which is better than Theorem 2. For a non-elementary hyperbolic group the set of all growth rates is well-ordered (Fujiwara and Sela), so there is a gap for each such group, in general without a formula. We found the matroid, part 2 of Theorem 1 as a statement about ranks, and Theorems 2 and 3 for other groups nowhere (searches on 2026-12-16; MathSciNet was not used).

**The assumption.** The proofs use only that `ZG` lies in a skew field `D` (Kielak and Linton work in the same generality). Then everything holds with `b_D(H) = dim_D Z(H) - 1` in the place of the first L2-Betti number, where `Z(H)` is the space of cocycles `H → D`, for `G` and for its nontrivial finitely generated subgroups; in particular `b_D(G) = r(X) - 1`. We do not claim that every torsion-free group has this property. Over the field with two elements the corresponding statement is false in general: there is a torsion-free group `G` for which `F_2[G]` has zero divisors (OpenAI, 2026).

**Open.** Does `v(G,S) ≥ 2b + 3 - 2/(b+1)` hold for all `S` if `G` has one end? For surface groups it does (Fujiwara, Kim and Tanaka). In general it does if `|A| ≤ (3/2)·r(A)` for all `A ⊂ X` (Sections 4 and 5 of the proof). And what are the sharp gaps for groups with torsion?

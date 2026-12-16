---
rg: 2
id: lef-monsters-covered-by-conjugates-of-one-subgroup
kind: claim
title: "A finitely generated limit of finite simple groups can be the union of the conjugates of one malnormal subgroup A, and can be divisible; A can be any nontrivial subgroup of Q, and any countable locally finite group without involutions and of infinite exponent"
distinct_from:
  sofic-torsion-free-tarski-monsters-exist: "there the maximal cyclic subgroups are not controlled; here all maximal subgroups are conjugate and isomorphic to a given group"
  lef-torsion-monsters-with-unbounded-primes: "there the maximal subgroups have infinitely many different prime orders; here they are all conjugate to one given infinite group"
---

A finite group is never the union of the conjugates of a proper subgroup (Jordan), and a nontrivial finite group is never divisible: in a group of order `n` every `n`-th power is trivial. Finitely generated limits of finite groups can have both properties.

A subgroup `A` of `T` is *malnormal* if `A ∩ tAt^{-1} = 1` for all `t ∈ T − A`. Limits are limits in the space of marked groups. Finitely generated groups that are limits of finite groups are called LEF; they are sofic.

**Theorem.** Let `G` be a torsion-free non-elementary hyperbolic group that is virtually special, for example a free group of rank 2, and let `Q ⊂ G` be finite. Let `A` be

- (i) a nontrivial subgroup of the additive group of the rational numbers, or
- (ii) a countable locally finite group without elements of order 2, in which the orders of the elements are unbounded.

Then `G` has a quotient `T`, with `G -> T` injective on `Q`, and `T` has a subgroup `Â ≅ A` such that

1. `T` is infinite and simple, and it is a limit of non-abelian finite simple groups; so it is LEF and sofic;
2. `Â` is malnormal, and `T` is the union of the conjugates of `Â`;
3. every proper subgroup of `T` is contained in a conjugate of `Â`. So the maximal subgroups of `T` are the conjugates of `Â`, and two nontrivial elements that are not in the same conjugate of `Â` generate `T`.

In (ii) the condition on elements of order 2 is necessary: if an infinite simple group `T` has a proper malnormal subgroup `Â` with property 3, then `Â` has no element of order 2.

**Examples.**

- `A = Z`. `T` is a torsion-free Tarski monster with an element `z` such that every element of `T` is conjugate to a power of `z`.
- `A = Q`. `T` is torsion-free and divisible, with unique roots: for `g ∈ T` and `n ≥ 1` the equation `x^n = g` has exactly one solution. All proper subgroups are locally cyclic.
- `A = Z(p^∞)`, the quasi-cyclic group, `p` an odd prime. `T` is an infinite simple finitely generated divisible `p`-group, and all its proper subgroups are cyclic or quasi-cyclic.
- `A` the direct sum of all finite groups of odd order, one from each isomorphism class. `T` is a torsion group that contains every finite group of odd order, and all its proper subgroups are locally finite.

`T` determines `A` up to isomorphism. As there are `2^aleph_0` subgroups of the rational numbers up to isomorphism, there are `2^aleph_0` such groups `T`.

**What this says about approximation.** `T` acts transitively on the infinite set `T/Â`, and every nontrivial element has exactly one fixed point. A nontrivial finite group has no such action on a set with more than one point, since the average number of fixed points of a transitive action is 1 and the identity has more. `T` satisfies every universal sentence that is true in all finite groups. But the simplest statements with a change of quantifiers ("every element is a square", "every element is a cube", ..., for divisible `A`) can all be true in `T`, and no nontrivial finite group satisfies all of them. `T` is not residually finite and not finitely presented.

**What limits of this kind cannot have.** Let `T` be the direct limit of a sequence of epimorphisms of hyperbolic groups.

- (a) If `T` has only finitely many conjugacy classes, then `T` has finite exponent. In particular no element of infinite order is conjugate to a proper power of itself, and the monsters above have infinitely many conjugacy classes.
- (b) Every finitely presented subgroup of `T` embeds in one of the hyperbolic groups. So if these are virtually special, as here, every finitely presented subgroup of `T` is residually finite.

We do not know whether an infinite finitely generated LEF group can have finitely many conjugacy classes. (Sapir, arXiv:0704.2899, Problem 1.2, asks for amenable groups of this kind.)

**Earlier work.** Without approximation much of this is known. For `A = Z`, Minasyan (*On residualizing homomorphisms preserving quasiconvexity*, Comm. Algebra 33 (2005), arXiv:math/0406126, Corollary 3) constructs simple quotients with properties 2 and 3 of every torsion-free non-elementary hyperbolic group; our construction follows the same scheme: an HNN extension puts an element into the subgroup, and a quotient absorbs the new letter. For countable `A` without involutions and with an element of large or infinite order, Ivanov and Ol'shanskii (*Some applications of graded diagrams in combinatorial group theory*, 1991, Theorem 17, quoted after Cutolo–Smith–Wiegold, J. Algebra 293 (2005)) embed `A` in a 2-generated simple group that is the union of the conjugates of `A`; for torsion-free `A` see also Osin (Ann. of Math. 172 (2010)) and Minasyan (Comment. Math. Helv. 84 (2009)), there with `A` malnormal. Khan (arXiv:2002.08540, Theorem 1.5) prescribes the maximal subgroups, up to isomorphism, among the subgroups of `Q`. Ol'shanskii (*Geometry of defining relations in groups*, Theorem 35.1) and Obraztsov control all proper subgroups, but with additional cyclic ones. The first nontrivial finitely generated divisible group is due to Guba (*A finitely generated complete group*, 1986), who also has a non-cyclic group in which every element is conjugate to a power of one element. Periodic divisible examples are due to Ivanov and Ol'shanskii, and divisible quotients of torsion-free hyperbolic groups to Mikhajlovskii and Ol'shanskii (1998). Ersoy has a finitely generated divisible periodic group that is *not* sofic.

New here is that such groups can be limits of finite, even of finite simple, groups. We found no nontrivial finitely generated divisible group, and no infinite finitely generated group with one conjugacy class of maximal subgroups, that is stated to be LEF or sofic (search of 2026-12-16; several of the older papers were seen in summaries or quotations only). The union property alone is easy: a free group is the union of the conjugates of a suitable proper subgroup, and it is residually finite.

For `A = Z` the theorem contains a positive answer to the second half of Question 6.1 of Ersoy (arXiv:2610.42140), which was answered before in `sofic-torsion-free-tarski-monsters-exist`. Locally finite groups `A` of finite exponent are not covered; for `A` of prime order the statement would imply a positive answer to the first half of that question, which is open.

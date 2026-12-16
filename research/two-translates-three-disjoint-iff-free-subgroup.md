---
rg: 2
id: two-translates-three-disjoint-iff-free-subgroup
kind: claim
title: A group has a subset A with two translates covering the group and three pairwise disjoint translates iff it contains a free group of rank 2
distinct_from:
  three-element-doubling-sets-are-free-bases: that counts products of a three-element set with all finite sets; this is about one infinite subset A of the group and compares how many of its translates cover the group with how many are pairwise disjoint.
  every-group-is-monotileable: that asks for tiles containing a given finite set; item 2 here only says that in an amenable group equality of the two numbers is the same as a tiling.
---

**Notation.** Γ is an infinite group and A ⊆ Γ. Translates are right translates Ag. Let cov(A) be the least number of translates of A with union Γ (∞ if no finite number is enough), and pack(A) the supremum of the sizes of families of pairwise disjoint translates of A. Replacing A by its inverse turns right translates into left ones. These are the covering and packing numbers of Protasov, *Packings and coverings of groups: some results and open problems*, Mat. Stud. 33 (2010), 115–119 ([pdf](http://matstud.org.ua/texts/2010/33_2/115-119.pdf)), who uses left translates.

**Statement.**

1. *Thin and wide sets.* Let F ⊂ Γ∖{1} have n elements. There are a set A in which no two distinct elements a, b have a⁻¹b ∈ F, and a set K with at most 2n+1 elements and AK = Γ. For every n the number 2n+1 is best possible for some Γ and F. On the other side, for some Γ there are sets F of every size n for which |K| = 2 is enough.
2. *Amenable groups.* Let Γ be countable and amenable. Then pack(A) ≤ cov(A) for every A with cov(A) finite. For a finite D ⊂ Γ there are A and K with the translates Ad (d ∈ D) pairwise disjoint, AK = Γ and |K| = |D| if and only if D is a tile: Γ is the disjoint union of the sets tD, t ∈ T, for some T.
3. *Two against three.* The following are equivalent: (a) Γ has a subset A with cov(A) = 2 and pack(A) ≥ 3; (b) Γ has a subset A with cov(A) = 2 and pack(A) = ∞; (c) Γ contains a free group of rank 2. Every set A as in (a) has pack(A) = ∞.
4. *Two cells.* Γ has a partition Γ = A ⊔ B in which both A and B have at least three pairwise disjoint translates if and only if Γ contains a free group of rank 2.

**In a picture.** Two translates Ad, Ad' are disjoint if and only if a⁻¹b ≠ d(d')⁻¹ for all a, b ∈ A. So for a finite set D the condition "the translates Ad, d ∈ D, are pairwise disjoint" says that A is thin for F = DD⁻¹∖{1}. This condition and "AK = Γ" are closed and invariant under left shifts. So the sets A that satisfy both form a closed shift-invariant subset X(D,K) of the compact space of all subsets of Γ, a subshift of finite type. If |K| < |D|, no invariant probability measure lives on X(D,K). Item 3 says for which groups X(D,K) can be nonempty with |K| = 2 < |D|.

**What is known.** Item 1 is the usual greedy argument. The inequality in item 2 is in Protasov's paper (p. 117). The step from (c) to (b) is contained in his Theorem 1. The step from (a) to (c), and item 4, follow in a few lines from the Jónsson–Dekker theorem (a group has Tarski number 4 if and only if it contains a free group of rank 2); for (a) ⇒ (c) the proof also gives a direct ping-pong argument with explicit free generators. We found no earlier statement of (a) ⇒ (c), after several web searches on 2026-12-16 by the author and the referee; it may be folklore. Item 4 is the case n = 2 of a condition on partitions into n cells that is discussed in [arXiv:1303.4612](https://arxiv.org/abs/1303.4612), Problem 10.11, in connection with amenability. It was pointed out by the referee.

**What comes next.** Without free subgroups three translates are the least possible, and three are enough in some torsion groups: `positive-l2-betti-gives-one-set-paradox`. Protasov's Problem 4 asks whether every nonamenable group has a set A with cov(A) < pack(A) < ∞: `one-set-paradox-in-every-nonamenable-group`.

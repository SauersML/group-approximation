---
rg: 2
id: fp-group-with-almost-invariant-vectors-everywhere
kind: claim
title: There are infinite finitely generated simple groups for which each unitary representation has almost invariant vectors
distinct_from:
  free-minimal-z2-action-with-fp-derived-full-group: that constructs the finitely presented group; this is about its unitary representations.
  characters-of-full-groups-of-almost-finite-systems: that lists the characters of such groups; this draws a conclusion for all unitary representations.
---
A unitary representation of a group `Λ` has *almost invariant vectors* if for every finite set `S ⊂ Λ` and every `ε > 0` there is a unit vector that each element of `S` moves by less than `ε`. For a group with Kazhdan's property (T) only the representations with a fixed vector have them. We ask for the opposite extreme: **every** representation on a nonzero Hilbert space has almost invariant vectors.

For `C*(Λ)`, the full C*-algebra of the group, this says exactly that it has only one maximal ideal, the kernel of the trivial representation (Section 1 of the proof).

**Theorem.** There are infinite finitely generated groups with this property, even simple ones. In detail:
1. *(Criterion.)* Let `Λ` be a countable amenable group such that `Re τ(g) >= 0` for all extreme characters `τ` of `Λ` and all `g ∈ Λ`. Then every nonzero unitary representation of `Λ` has almost invariant vectors.
2. Let a countable group `G` act on the Cantor set, minimally and almost finitely, and let the commutator subgroup `A(G)` of its topological full group be amenable. Then `A(G)` has this property.
3. The commutator subgroups of the topological full groups of infinite minimal subshifts are infinite finitely generated simple groups with this property.
4. There is also a finitely presented one, given the OpenAI preprint that is cited in `fp-simple-amenable-polygon-exchange-groups`.

**The printed question.** J. Carrión, M. Dadarlat and C. Eckhardt, *On groups with quasidiagonal C*-algebras*, arXiv:1210.4050, page 14, Question 3.7: "Are there any non-trivial groups Λ such that C*(Λ) has a unique maximal ideal? (Such a group would have to be amenable)."

As printed, the question has the answer yes by older or known results, and we do not claim it. An easy example is the group of even permutations of the natural numbers that move only finitely many points: Section 5 of the proof gives the argument in a few lines. Hall's universal group is another example (R. Grigorchuk, M. Musat and M. Rørdam, arXiv:1604.08774, page 23, with a theorem of Bonvallet, Hartley, Passman and Smith from 1976). These groups are increasing unions of finite groups, so they are not finitely generated. We found no finitely generated example in the literature.

**How far it is from known results.** Part 3 follows from the list of characters for `G = Z` by A. Dudko and C. Medynets (arXiv:2602.16885v1, Theorem 1.1), the theorem of K. Juschenko and N. Monod that these groups are amenable, and the criterion, whose proof has ten lines. Its first step, to average to an extreme trace on a quotient and then to use a list of characters, is in the proof of Theorem 4.6 of K. A. Brix, C. Bruce, K. Li and E. Scarparo (arXiv:2403.13645), for a group whose only extreme characters are 1 and the regular one, in the case that Thompson's group `F` is amenable. The case of nonnegative characters, by Kesten's theorem, is added here. Part 4 needs the list of characters for actions of `Z^2`, which is our theorem `characters-of-full-groups-of-almost-finite-systems`.

**Simple consequences for any group with the property.** It is amenable, because the regular representation has almost invariant vectors. It has no nontrivial finite quotient and no nontrivial homomorphism to an abelian group. In fact every finite-dimensional unitary representation is trivial, since in finite dimension almost invariant vectors give a fixed vector, and one can pass to the complement. Every quotient has the property too.

**What it does not say.** Not every infinite simple amenable group has the property. The union of the finite symplectic groups `Sp_{2n}(F_5)` is simple and locally finite, and it has a representation without almost invariant vectors (Section 6 of the proof; found by the reviewer with standard facts on Weil representations; it may be known, since only one search was made for it). The condition in part 1 is sufficient but not necessary: the group of finite even permutations has the property, and some of its characters take negative values. We do not know a torsion-free example.

**Rests on.** `characters-of-full-groups-of-almost-finite-systems`; `free-minimal-z2-action-with-fp-derived-full-group` for part 4 only, and with it the OpenAI preprint; the theorem of D. Kerr and P. Naryshkin that free actions of `Z` and `Z^2` on the Cantor set are almost finite (arXiv:2107.05273); Juschenko and Monod (Ann. of Math. 178 (2013)) and Matui (Internat. J. Math. 17 (2006), Theorems 4.9 and 5.4) for part 3; Kesten's theorem on random walks on amenable groups.

**Search** (2026-12-16): the index of this repository; four web searches; nine searches by the reviewer (five for part 1 and for finitely generated examples, one for the easy example, one for the symplectic groups, two to check citations); the text of arXiv:1604.08774, arXiv:2503.09548 and arXiv:2403.13645; the titles of the 40 papers that Semantic Scholar lists as citing the source; one search in Zenodo. E. Formanek and J. Lawrence, Israel J. Math. 23 (1976), on the group algebra of the infinite symmetric group, may contain the easy example; we did not read it.

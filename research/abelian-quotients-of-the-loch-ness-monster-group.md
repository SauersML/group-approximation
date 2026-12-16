---
rg: 2
id: abelian-quotients-of-the-loch-ness-monster-group
kind: claim
title: "A countable abelian group is a quotient of the mapping class group of the Loch Ness monster surface exactly if it is divisible plus bounded"
artifacts:
  - research/artifacts/infinite-surfaces/quotients.svg
---

![Two lists. Quotients: the rational numbers, every finite abelian group, infinitely many copies of Z/5, Q/Z. Not quotients: the integers, the fractions with denominators 1, 2, 4, 8 and so on, and the sum of all Z/p over all primes p](artifacts/infinite-surfaces/quotients.svg)

Let `L` be the surface of infinite genus with one end and without boundary (the Loch Ness monster), and `Map(L)` the group of its orientation-preserving homeomorphisms up to isotopy.

**Theorem.** A countable abelian group `A` is a quotient of `Map(L)` if and only if `A` is a direct sum `D + B`, where `D` is divisible and `B` has bounded exponent (that is, `nB = 0` for some `n > 0`).

**Also.** The abelianization `H_1(Map(L); Z)` is a cotorsion group: `Ext(Q, H_1(Map(L); Z)) = 0`.

**Examples.** The rational numbers are a quotient, and so are `Q/Z`, every finite abelian group, and the sum of infinitely many copies of `Z/5`. The integers are not, nor are the fractions with denominators `1, 2, 4, 8, ...`. For every prime `p` the group `Z/p` is a quotient, but the direct sum of all these groups, one for each prime, is not. Nor is the sum of all `Z/2^n`, `n >= 1`.

**In plain words.** Which countable commutative groups can be seen as a shadow of the symmetries of this surface? Exactly those in which either everything can be divided by every number, or some fixed number kills everything, or sums of the two kinds.

**The idea.** *Why not more.* On this surface one can do infinitely many symmetries at the same time, in disjoint rings. So one can solve infinitely many equations `x_1 = a_1 + 2 x_2`, `x_2 = a_2 + 3 x_3`, ... at once: in each ring only finitely many of them matter, and what remains is in a bounded part of the surface, where it does not count. Every quotient inherits this. But in a countable group that is not of the form `D + B` one can choose the `a_n` such that `x_1` is different from the first element of the list, from the second, and so on. *Why all these.* Give patterns in the rings values in `A`, as in `loch-ness-monster-group-maps-onto-every-finite-group`. This gives a homomorphism into an ultrapower of `A` that hits all constant sequences, and for `A = D + B` the ultrapower can be mapped back to `A`.

**The question.** Chandran, Patel and Vlamis, [Infinite-type surfaces and mapping class groups: open problems](https://www.patelp.com/uploads/2/5/7/9/25792573/inftypeproblems.pdf), Question 2.7: "Does there exist a finite (or countable) group that is not the quotient of a (finite-index subgroup of a) mapping class group of an infinite-genus surface?" The theorem does not answer this for countable groups, since it is about one surface and about abelian quotients of the whole group. It describes these completely.

**What was known.**

- Domat, with an appendix by Domat and Dickmann, [arXiv:2007.14929](https://arxiv.org/abs/2007.14929), Theorem A.1: the abelianization of `Map(L)` is a direct sum of a rational vector space of dimension `2^(aleph_0)` and a group whose divisible subgroups are all torsion. So the rational numbers are a quotient, and with them every countable divisible group.
- Lanier and Vlamis, [arXiv:2105.11280](https://arxiv.org/abs/2105.11280), Corollary 1.1: every homomorphism from `Map(L)` to a cm-slender group, for example to a free abelian group, is trivial.
- The "only if" half follows in a few lines from two printed results: Theorem 8 of Conner, Corson and Kent, *Homomorphisms from topological groups to inverse limits*, [arXiv:2607.01411](https://arxiv.org/abs/2607.01411), on homomorphisms from completely metrizable groups to countable groups, and the dense conjugacy class in `Map(L)` of Lanier and Vlamis. The derivation is on the proof page. We noticed this only after we had our own proof, which uses neither.
- New, as far as we know, are the groups of bounded exponent in the "if" half, the statement that `H_1(Map(L); Z)` is cotorsion, and the complete list.
- Barnea and Shelah, *The abelianization of inverse limits of groups*, Israel J. Math. 227 (2018), [arXiv:1608.02220](https://arxiv.org/abs/1608.02220): the abelianization of a countable product of perfect groups is cotorsion. Our first half uses the same principle for a group that is not a product.
- That a countable cotorsion group is divisible plus bounded is a known fact about abelian groups. The proof page has a short direct argument.

**What stays open.** Which countable groups that are not commutative are quotients of `Map(L)`? For finite groups the answer is: all.

**Status.** Proved in `abelian-quotients-of-the-loch-ness-monster-group-proof`, which uses the proof page for finite groups. Read by one fresh AI agent of the project, verdict "correct"; no human expert has read it. The reader found one wrong word (the second system of rings is not disjoint, its members share boundary circles) and made smaller remarks; all this is repaired, and the reader has not seen the text after it. The derivation of the "only if" half from printed results was found by another agent after the review and checked by the author of this page. The review is in `research-reviews/abelian-quotients-of-the-loch-ness-monster-group-proof.md`. It names as its weakest point the projection axioms on the page for index 2, which it did not compare with the printed versions. Searched on 16 December 2026 with WebSearch (countable quotients and abelianization of big mapping class groups, homomorphisms from completely metrizable groups to countable abelian groups) and in the papers named above: we found no earlier description of these quotients. This was a short search.

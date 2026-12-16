---
rg: 2
id: torsion-free-tarski-monsters-with-many-quasimorphisms
kind: claim
title: "There is a simple torsion-free Tarski monster on which every nontrivial element has positive stable commutator length, and the homogeneous quasimorphisms form an infinite-dimensional space"
distinct_from:
  nilradical-kourovka-21-48: "Nilradical was first to give a group without free subgroups of rank two that has a homogeneous quasimorphism that is not a homomorphism. That group has a central element of infinite order, and the quasimorphism is not zero there. Here the group is simple, all its proper subgroups are cyclic, and the quasimorphisms see every nontrivial element."
  finitely-generated-torsion-group-in-monod-shalom-class: "That group is a torsion group, so all its homogeneous quasimorphisms are zero; it is about coefficients in l^2. This is about real quasimorphisms, and the method for passing to a quotient is extended from powers t^m to long words."
  torsion-group-with-large-second-bounded-cohomology: "That is about bounded classes that are not zero in ordinary cohomology, on a torsion group. Here the classes come from quasimorphisms."
---

A *quasimorphism* on a group `G` is a function `q: G → R` for which `q(gh) - q(g) - q(h)` is bounded. It is *homogeneous* if `q(g^n) = nq(g)`. Homomorphisms are the trivial examples. Free groups have many nontrivial quasimorphisms, and so have all groups that act in a good way on a negatively curved space. All these groups contain free groups.

**The question behind it, and who answered it first.** Must a group with a nontrivial quasimorphism contain a free group of rank two? This is Problem 21.48 of the Kourovka Notebook (F. Fournier-Facio), and it was asked before by Fournier-Facio and Rangarajan ([arXiv:2301.03970](https://arxiv.org/abs/2301.03970), after Question 1.10) and by Campagnolo, Fournier-Facio, Lodha and Moraschini ([arXiv:2311.16259](https://arxiv.org/abs/2311.16259), last remark of Section 5). **The answer is no, and Nilradical, an AI project of Aluna Rizzoli, gave it first, on 12 December 2026** ([record](https://nilradical.ai/results/kourovka-21-48/); see `nilradical-kourovka-21-48`). Their group is a quotient of `F_2 × Z`. It has a central element of infinite order, and their quasimorphism is not zero on it. We found our proof later, on 16 December 2026, without knowing theirs. This page is about how far one can go in this direction.

**Theorem.** Let `Γ` be a torsion-free hyperbolic group that is not cyclic, for example a free group of rank two. Then `Γ` has a quotient `G` with the following properties.

1. `G` is infinite, simple and torsion-free, and every proper subgroup of `G` is cyclic. So `G` is a torsion-free *Tarski monster*, and it has no free subgroup of rank two.
2. For every element `u ≠ 1` of `G` there is a homogeneous quasimorphism `φ` on `G` with `φ(u) ≠ 0`. So the stable commutator length of every nontrivial element is positive.
3. The vector space of homogeneous quasimorphisms on `G` has infinite dimension. So `H_b^2(G; R)` has infinite dimension, too.
4. `H_b^2(G; l^2(G)) ≠ 0`.
5. Given finitely many elements `u` of the commutator subgroup of `Γ` and `ε > 0`, one can choose `G` such that the stable commutator length of these elements in `G` is at least `1 - ε` times the one in `Γ`.

So a group can have hardly any subgroups, and still infinitely many independent quasimorphisms, enough to see every single element.

**What was known.**

- Olshanskii built the first torsion-free Tarski monsters.
- R. Coulon, F. Fournier-Facio and M.-C. Ho, *First-order theory of torsion-free Tarski monsters*, [arXiv:2508.21244](https://arxiv.org/abs/2508.21244), Theorem B: there is a simple torsion-free Tarski monster with the opposite property. Its stable commutator length is zero, and it has no unbounded quasimorphism. So for torsion-free Tarski monsters the existence of quasimorphisms depends on the choice of the relations. We use their small cancellation theorems for hyperbolic groups and their theorem on lifting homomorphisms. The scheme of our limit is theirs, too: kill a word that puts a given element into a given subgroup, and lift the centralisers. New are the choice of the words and the way in which quasimorphisms pass through each step.
- Calegari, *Quasimorphisms and laws*, [arXiv:0909.4840](https://arxiv.org/abs/0909.4840): the stable commutator length is zero in every group that satisfies a law.
- Property 4 says that `G` is in the class `C_reg` of Monod and Shalom. `G` is not acylindrically hyperbolic, because such groups contain free groups. A torsion group with property 4 is in `finitely-generated-torsion-group-in-monod-shalom-class`.
- Burger, Ozawa and Thom, [arXiv:1010.0565](https://arxiv.org/abs/1010.0565): a group with a nontrivial quasimorphism is not Ulam stable. So `G` is not Ulam stable. (With the group of Nilradical this already answers the first two parts of Question 1.10 of arXiv:2301.03970. The last part, about torsion groups, is treated in `torsion-groups-need-not-be-ulam-stable`.)

**The idea of the proof.** `G` is a limit of hyperbolic groups. In each step one long word `w` is killed. A quasimorphism can survive only if it is bounded on the powers of `w`. There are many words that do what is needed, and the values of a given quasimorphism on them lie in a comparatively short interval. So two of them, `A` and `A'`, have almost the same value. For `w = γAA'^(-1)` the value is bounded, while `w` is as long as we like. A small multiple of the function that counts `w` then corrects the quasimorphism to one that is bounded on the powers of `w`. This one passes to the quotient, with a defect that is only a little larger: the axis of `w` becomes a long circle in the quotient, one cuts this circle at a random point, and takes an average. This step is from the page on torsion groups. Nilradical's proof is different: they kill `x^nz^j` with the central element `z`, and count in polygons how often a relation is used.

**Search.** 16 December 2026: about 20 queries in the arXiv listings (quasimorphisms, bounded cohomology or stable commutator length together with free subgroups, laws, small cancellation, Tarski monsters), Zenodo, web searches, Calegari's book, the Kourovka Notebook of December 2026, the titles of OpenAI's preprints, and this repository. The first round of these searches missed Nilradical's answer to Problem 21.48. We found it, on a page of this repository, after the proof was written. We found no earlier torsion-free Tarski monster with a nontrivial quasimorphism.

**Status.** Proved in `torsion-free-tarski-monsters-with-many-quasimorphisms-pf`. One fresh AI agent of the project was asked to find an error. It read the proof line by line, by hand, and compared the quoted theorems with the TeX sources of four of the cited papers. It found no wrong step and no gap. Its small points were repaired afterwards, and these repairs were not read again. It did not check the dates and the priority claims. No human expert has read it, and it is not formalized.

---
rg: 2
id: op-locally-finite-simple-groups-have-slow-generators
kind: claim
title: Every countable infinite locally finite simple group has an infinite slow generating set
---

**The full answer is by others.** Nilradical v2.0.0, an AI project of Aluna Rizzoli, proved on 12 December 2026, also in Lean, that *every* countable infinite group has an infinite slow generating set: [Infinite generating sets of unbounded width](https://nilradical.ai/results/kourovka-18-83/). So the statement below is a special case of an earlier theorem. This page is of 16 December 2026; what it has of its own is another proof for these groups.

A generating set `X` of a group `G` is *slow* if for every `n` some element of `G` is not a product of at most `n` elements of `X ∪ X^{-1}`. A group is *locally finite* if every finite subset generates a finite subgroup.

**Statement.** Every countable infinite locally finite simple group has an infinite slow generating set.

**The printed question.** Kourovka Notebook 16.88 (G. M. Bergman) and 18.83 (B. Poizat) ask for a countable infinite group without an infinite slow generating set, see op-countable-groups-have-slow-generating-sets. There is none, by the theorem of Nilradical. This claim was a partial answer: it shows that such a group has no infinite locally finite simple quotient. For locally finite simple groups that are linear it is part of op-slow-generators-from-equations-or-topology.

**Idea.** To add an element `h` to the set of generators, write it as a product `h = y_1y_2…y_M` of many random elements of a large finite subgroup, where any `M − 1` of the `y_i` are independent. A short word in the `y_i` does not use all of them, so it is a word in independent random elements. By the classification of finite simple groups, `G` is linear, or the finite subgroup has a simple quotient that acts on a large set or, up to scalars, on a space of large dimension, and in which any given finite subgroup still embeds. One follows a point or a vector along the word. Either it gets lost, and then the word almost never has a prescribed value, or its way is so predictable that the value was a short word before. If all elements of `G` move only few dimensions, this can fail, but then the number of dimensions that an element moves is itself an unbounded length function, and the elements of small length form a slow generating set.

**What is used.** The classification of finite simple groups, Mal'cev's local theorem on linear groups, part 2 of op-slow-generators-from-equations-or-topology for the linear case, and Witt's theorem. The rest is elementary.

**Priority.** Searched on 2026-12-16: this repository, the web and arXiv for slow generating sets, Cayley bounded groups and the Bergman property together with countable and with locally finite groups; the texts of arXiv:1510.01689, arXiv:1811.12154, arXiv:math/0411466 and of A. Khelif's note (C. R. Acad. Sci. Paris 342 (2006) 377–380). These searches missed the theorem of Nilradical (12 December 2026), which contains this one. MathSciNet was not checked.

**A second way, from the literature.** Most of the theorem follows from two papers. By A. Jarnevic, D. Osin and K. Oyakawa, *Generic length functions on countable groups*, arXiv:2206.10712, Corollary 1.6, every countable mixed-identity-free group has an unbounded Cayley graph, that is, a slow generating set. By H. Bradford, K. Ersoy, J. Schneider and A. Thom, *Mixed identities for simple locally finite groups*, arXiv:2608.14537, Theorem A, an infinite simple locally finite group has a mixed identity only if it is an alternating group `Alt(Ω)`, a classical finitary linear group over a finite field, a finitary symplectic group over an infinite locally finite field, or a group of Lie type `B_n`, `C_n`, `F_4` or `G_2` over an infinite locally finite field. In the first three cases the size of the support, or the rank of `x − 1`, is an unbounded length function that is invariant under conjugation, and the elements of small length generate. The groups in the last case are linear. This way is shorter and rests on more. The proof given here does not use these two papers.

## Attempts

- The first version of this page (16 December 2026) called the claim "a partial answer" to an open question and did not name Nilradical. Our searches had not found its page.

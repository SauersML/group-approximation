---
rg: 2
id: finite-groups-as-full-symmetry-of-holomorphic-voas
kind: claim
title: "Every finite group is the full automorphism group of a holomorphic vertex operator algebra with V_1 = 0, for infinitely many central charges (the proof uses a preprint of Riesen, November 2026)"
---

**What the proof depends on.** Fixed points of a finite group on a strongly rational vertex operator algebra are strongly rational. This follows from R. McRae, [arXiv:1910.13226](https://arxiv.org/abs/1910.13226)
(Comm. Math. Phys. 383, 2021), Corollary 4.23, and Corollary 7.1 of A. Riesen, [arXiv:2611.03611](https://arxiv.org/abs/2611.03611), version 1 of 2 November 2026. The second is a preprint, not refereed as far as we know. Two AI
readers of this project, one of them the author of the proof given here, read its proof line by line and found it correct, taking theorems of Li and of Noether as quoted there. Of McRae's paper
only the corollary and its short proof were read, not the results they rest on (his Theorems 4.15 and 4.17, Carnahan and Miyamoto for cyclic groups, Huang). Without the preprint the proof given here does not work: for solvable groups the fact was known before (M. Miyamoto;
S. Carnahan and M. Miyamoto), but the group K used here is not solvable.

**In plain words.** Every finite group is the symmetry group of some network of points and lines. Here such a network is built into a vertex algebra made of many copies of the monster's algebra, in such a way
that in the end only the symmetries of the network remain. So every finite group is the complete symmetry group of a vertex algebra of the best kind, and to have such an algebra is nothing special for a group.

## Statement

**Theorem.** Let G be a finite group. There are infinitely many n and, for each, a simple, strongly rational, holomorphic
vertex operator algebra W of central charge 24n, with W_0 = C, W_1 = 0, not a tensor product of two smaller ones, such that
Aut(W) is isomorphic to G.

So for each of J1, J3, J4, O'N, Ly, Ru there is a holomorphic W whose symmetries are exactly that group, and
T_g(tau) = Tr(g q^{L_0 - n} | W) is a modular function of a congruence subgroup for every g in it.

"Strongly rational" = simple, CFT type, self-dual, rational, C2-cofinite. "Holomorphic" = strongly rational, with W itself as
its only irreducible module.

**What it answers.** R. E. Borcherds, [*Problems in moonshine*](https://math.berkeley.edu/~reb/papers/iccm/iccm.pdf) (about 2000), Problem 9, asks: "Is there anything like moonshine for the 6 sporadic groups not
involved in the monster group?", and adds that "most finite simple groups act naturally on vertex algebras, and an obvious question is
whether they all do". The theorem settles one formal reading. It is not moonshine for the six groups: it shows that being the full
symmetry group of a holomorphic VOA, with modular traces, is no restriction on a finite group.

See `moonshine-problem-9-the-six-other-groups`, Form A.

## Relation to earlier work

R. Griess and C. H. Lam, [arXiv:1308.2270](https://arxiv.org/abs/1308.2270), have vertex algebras over commutative rings on which Chevalley groups act as automorphisms (we read the abstract only). That the permutation part
brings no obstruction is due to D. Evans and T. Gannon, [arXiv:1804.11145](https://arxiv.org/abs/1804.11145). We found no earlier text in which every finite group is a full automorphism group of a holomorphic vertex operator
algebra. The search was by web, mostly in excerpts; MathSciNet and zbMATH were not searched.

Proof: page `finite-groups-as-full-symmetry-of-holomorphic-voas-proof`.

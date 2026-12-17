---
rg: 2
id: mass-formula-holomorphic-vertex-algebras-c24
kind: claim
root: true
title: "OPEN: there is a mass formula for all holomorphic vertex operator algebras of central charge 24 together, in which the monster vertex algebra counts with one over the order of the monster"
---

**OPEN (looked up on 2026-12-17).** Mass formulas are known inside certain families of these algebras. We found none for all of them together.

**In plain words.** There are 24 even unimodular lattices in dimension 24. One can check that none is missing by adding one over the number of symmetries of each: the sum is known in advance, by a formula of Smith, Minkowski and Siegel. There are 71 known vertex algebras of the same kind, and the last of them has the monster as its symmetry group. Is there a sum, known in advance, to which they add up?

## The question

The idea is that of S. Möller and B. Rayhaun, [arXiv:2408.07117](https://arxiv.org/abs/2408.07117) (2024), Section 6, point (2): "one might fantasize that there is a 'quantum' mass formula which counts vertex operator algebras in a bulk genus"; they add that it would presumably lead to a proof that `V♮` is unique. For central charge 24 the holomorphic algebras are one bulk genus. The form below, with a weight `w`, is our wording (2026). Call a vertex operator algebra "holomorphic" if it is strongly rational and has only one irreducible module.

*Is there a natural weight `w(V) > 0` for every holomorphic vertex operator algebra `V` of central charge 24, equal to `1/|Aut(V)|` (up to one common factor) when `Aut(V)` is finite, such that the sum of all `w(V)` is given by a closed formula that does not use the list?* That the sum is finite is part of the question, since it is not known that only finitely many such algebras have `V_1 = 0`.

Two remarks, both elementary:

* **The weight is the difficulty.** If `V_1` is not 0, then `Aut(V)` is infinite, since it contains the Lie group that belongs to `V_1`. So `1/|Aut(V)|` has no direct meaning there. For the monster vertex algebra `V♮` it is one over the order of the monster.
* **The mean value holds one number.** The character of `V` is `J + dim V_1`, where `J = j - 744`. So the weighted mean of the characters is `J` plus the weighted mean of `dim V_1`. A formula of Siegel-Weil type in central charge 24 would predict that one mean.

## What is known

* **The list.** A. N. Schellekens (1993) found 71 possible Lie algebras `V_1`. Each occurs, and for `V_1 ≠ 0` it determines `V`; this is the work of many authors, summed up in J. van Ekeren, C. H. Lam, S. Möller and H. Shimakura, [arXiv:2005.12248](https://arxiv.org/abs/2005.12248) (Adv. Math.). A uniform construction from the Leech lattice, for `V_1 ≠ 0`: S. Möller and N. Scheithauer, [arXiv:1910.04947](https://arxiv.org/abs/1910.04947) (Ann. of Math.). That `V♮` is the only one with `V_1 = 0` is a conjecture; S. Xu, [*Ising equations and the uniqueness of the moonshine vertex operator algebra*](https://doi.org/10.5281/zenodo.25198086) (Zenodo, 14 December 2026), proposes a computer-assisted proof of it. We read only the abstract.
* **A mass, defined.** Y. Moriwaki, *Genus of vertex algebras and mass formula*, [arXiv:2004.01441](https://arxiv.org/abs/2004.01441) (2020; Math. Z., 2021). Two vertex algebras with chosen Heisenberg subalgebras are in the same genus if they become isomorphic, as such pairs, after tensoring with `V_{II_{1,1}}`. Each member counts with `1/|G|`, where `G` is the group of those automorphisms of its maximal lattice that come from the vertex algebra. Theorem 4.16: this mass is the mass of the lattice genus times the index of a group, when that index is finite.
* **The genera in central charge 24.** S. Möller and B. Rayhaun, [arXiv:2408.07117](https://arxiv.org/abs/2408.07117) (2024), Example 4.18: the 71 algebras fall into 12 such genera (following G. Höhn, [arXiv:1708.05990](https://arxiv.org/abs/1708.05990)). The first is that of the 24 Niemeier lattices, the last contains only `V♮`.
* **The mean of the characters inside one genus.** The same paper gives the mass of each of the 12 genera (Table 2), and Conjecture 5.7: a Siegel-Weil identity, for lattices of rank at least 3. It is checked there for the genus with 17 members and lattices of rank 16, where the mean of `dim V_1` is `1488/17`. We found no proof of the conjecture.

**What is missing.** These masses are counted genus by genus, with no rule for comparing two genera. And they do not see the monster: `V♮` has no Heisenberg subalgebra of weight one, its lattice is 0, so `G` is trivial and the mass of its genus is 1 (arXiv:2408.07117, Table 2, row L).

**What we read.** The introduction of arXiv:2004.01441; Sections 4.2, 4.4, 4.5, 5.4, 5.5 and 6 of arXiv:2408.07117; the abstracts of the others.

## Attempts

None yet that reached a result.

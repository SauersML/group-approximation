---
rg: 2
id: moonshine-problem-8-natural-constructions
kind: claim
root: true
title: "PARTLY OPEN: natural constructions, with visible symmetries, of the generalized Kac-Moody algebras whose denominators are automorphic forms (Borcherds, Problems in moonshine, Problem 8); done for a number of families, no natural construction known for 8 of the 85 types on the newest list"
---

**PARTLY SETTLED (looked up on 2026-12-17).** Many of these algebras are now constructed from vertex algebras. For eight types on the newest list no natural construction of any kind is known.

**In plain words.** One can always write down such a Lie algebra by generators and relations, but then its symmetries are invisible: nobody would find the monster in the relations of the monster Lie algebra. The problem asks for constructions in which the symmetry group is there from the start.

## The question

R. E. Borcherds, [*Problems in moonshine*](https://math.berkeley.edu/~reb/papers/iccm/iccm.pdf), Problem 8 (written about 2000): find natural constructions of the generalized Kac-Moody algebras of Problems 6 and 7. He mentions the suggestion of J. Harvey and G. Moore to realize them by BPS states or by the cohomology of moduli spaces of vector bundles on surfaces.

**The precise part that is open.** K. Sun, H. Wang and B. Williams, [arXiv:2609.15658](https://arxiv.org/abs/2609.15658) (September 2026), list 85 semisimple Lie superalgebras that belong to the 27 automorphic products of singular weight on lattices `2U + L`. For the following eight, given by type and level, no natural construction is known, and the authors call it a challenging open problem:

* `A_{1,16}`, `A_{1,8}^2`, `A_{1,4}^4`, `A_{2,9}`;
* `osp(1|2)_{36}`, `osp(1|2)_9 + A_{1,12}`, `osp(1|4)_{10}`, `osp(1|2)_3 + A_{1,4} + A_{2,6}`.

*Is there, for each of them, a vertex superalgebra, defined without using the Lie superalgebra, whose BRST cohomology is a generalized Kac-Moody superalgebra with the given superdenominator?*

## What is known

* **By strings on a vertex algebra (BRST cohomology), the sense closest to the question.** The monster Lie algebra (Borcherds, 1992). The fake baby monster Lie algebra: G. Höhn and N. Scheithauer, *A natural construction of Borcherds' fake baby monster Lie algebra*, Amer. J. Math. 125 (2003), 655-667. Ten algebras of squarefree level: S. Möller, [arXiv:1905.09629](https://arxiv.org/abs/1905.09629) (Comm. Math. Phys., 2021), who writes that this gives a positive answer to the question of Borcherds for these ten; four of them, under an assumption, in T. Creutzig, A. Klauer and N. Scheithauer, [arXiv:0801.1829](https://arxiv.org/abs/0801.1829). And eight Lie superalgebras of physical states of a chiral superstring on 24 free fermions, one for each semisimple Lie algebra of dimension 24: S. Harrison, N. Paquette, D. Persson and R. Volpato, *Fun with F24*, [arXiv:2009.14710](https://arxiv.org/abs/2009.14710) (2020), who prove that all eight are Borcherds-Kac-Moody superalgebras.
* **By twisting the fake monster algebra.** Sun, Wang and Williams count these twists as natural constructions; they cover the first two classes on their list, 69 + 8 = 77 types, and not the other eight. (For three of the eight, `A_{2,9}`, `A_{1,8}^2` and `A_{1,4}^4`, the cycle shape does belong to a class of `Co_0`, but the authors call the relation to the twisted algebra unclear.) (For three of the 27 products the twist and the algebra on the list differ by one imaginary simple root.) One can be stricter: Möller writes that Borcherds obtained his algebras by twisting the denominator identity, and *then* asked for natural constructions. In that sense the twist is where the question starts, and one wants a vertex algebra behind it.
* **For elements of the monster.** S. Carnahan, [arXiv:1208.6254](https://arxiv.org/abs/1208.6254), constructs a Lie algebra for each element of the monster, with a projective action of the centralizer, from twisted modules of `V♮`.
* **BPS states, physical arguments.** N. Paquette, D. Persson and R. Volpato, [arXiv:1601.05412](https://arxiv.org/abs/1601.05412): heterotic strings whose BPS states form a module over the monster Lie algebra and its relatives. S. Kachru and A. Tripathy, [arXiv:1702.02572](https://arxiv.org/abs/1702.02572), propose the fake monster Lie algebra as a broken symmetry of the heterotic string. S. Harrison, N. Paquette, D. Persson and R. Volpato, [arXiv:2107.03507](https://arxiv.org/abs/2107.03507) (Ann. Henri Poincaré, 2022).
* **Cohomology of moduli spaces of sheaves.** B. Davison, L. Hennecart and S. Schlegel Mejia, [arXiv:2303.12592](https://arxiv.org/abs/2303.12592) (2023, version 5 of November 2025): the BPS algebra of semistable sheaves of fixed slope on a K3 surface is the positive half of the enveloping algebra of a generalized Kac-Moody algebra. This is a mathematical form of the suggestion of Harvey and Moore. We found no statement that one of the algebras with an automorphic denominator arises in this way.

**Outside that list.** It counts products of singular weight on lattices `2U + L`. Cuspidal products, as in the work of Gritsenko and Nikulin, lattices of another shape, and algebras of rank 2 such as the monster Lie algebra are not counted there. Whether every one of the 69 types of the first class has a complete string construction in print we have not checked type by type.

**What we read.** The abstracts, and the introduction and the end of Section 13 of arXiv:2609.15658.

## Attempts

None yet that reached a result.

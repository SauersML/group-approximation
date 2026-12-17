---
rg: 2
id: moonshine-problem-4-generalized-moonshine
kind: claim
title: "Norton's generalized moonshine conjecture: commuting pairs of elements of the monster give constants or genus zero functions, permuted by SL_2(Z) up to scalars (Carnahan, with Carnahan and Miyamoto, and Dong, Li and Mason): the answer to Problem 4 of Borcherds's Problems in moonshine"
---

**ESTABLISHED by citation (2026-12-17); items 3 and 4 rest on preprints (2012, last version 2016; and 2016, last version 2018).** This is a theorem of the authors named here and not a result of this repository; see `moonshine-problem-4-generalized-moonshine-citation`.

**In plain words.** Moonshine attaches a very special function to each element of the monster. Norton saw in 1987 that this should be the visible part of something larger: a function for each *pair* of commuting elements, such that the symmetries of the functions correspond to changing the pair.

**The question.** R. E. Borcherds, [*Problems in moonshine*](https://math.berkeley.edu/~reb/papers/iccm/iccm.pdf), Problem 4 (written about 2000): prove the conjectures in S. P. Norton's appendix to G. Mason's paper in the Arcata conference volume (1987).

**Statement**, in the form of Section 1 of Carnahan's survey [arXiv:1804.04161](https://arxiv.org/abs/1804.04161). There is a rule that attaches to each `g` in the monster `M` a graded projective representation `V(g)` of its centralizer, graded by rational numbers, and to each commuting pair `(g, h)` a holomorphic function `Z(g, h; τ)` on the upper half plane, such that

1. the series `Σ_n Tr(h~ | V(g)_n) q^(n-1)` converges to `Z(g, h; τ)`, for some lift `h~` of `h`;
2. `Z(g, h; τ)` does not change under simultaneous conjugation of `g` and `h`, up to a scalar;
3. each `Z(g, h; τ)` is constant or a Hauptmodul, that is, a generator of the function field of a genus zero group;
4. for each matrix `(a b; c d)` in `SL_2(Z)`, `Z(g, h; (aτ+b)/(cτ+d))` is proportional to `Z(g^a h^c, g^b h^d; τ)`;
5. `Z(g, h; τ)` is proportional to `J(τ)` if and only if `g = h = 1`.

**Who proved what**, by the same survey: 1, 2 and 5 follow from C. Dong, H. Li and G. Mason (1997); 4 from S. Carnahan and M. Miyamoto (2016); 3 from S. Carnahan (2012).

**What is left.** The scalars in 2 and 4.

* Norton proposed that they can be made roots of unity, and later (2001) 24th roots of unity.
* Roots of unity: proved for the functions that are not constant, S. Carnahan, [arXiv:1707.02954](https://arxiv.org/abs/1707.02954), Theorem 6.2 (Commun. Number Theory Phys., 2018). For the constant functions there was no control as of the survey (2018).
* The number 24 belongs to a class in the third cohomology of the monster, the moonshine anomaly. T. Johnson-Freyd, [arXiv:1707.08388](https://arxiv.org/abs/1707.08388) (Comm. Math. Phys., 2019), shows that its order is exactly 24. The survey, written before the last version of that paper, says that the proof then seemed to rest on conjectural parts of a dictionary between conformal nets and vertex operator algebras. By the same survey, Norton's statement about 24th roots amounts to this order being 24, *if* the anomaly controls the scalars, as M. Gaberdiel, D. Persson and R. Volpato conjectured (2013). We found no proof of that link for all pairs.

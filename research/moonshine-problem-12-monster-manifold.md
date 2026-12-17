---
rg: 2
id: moonshine-problem-12-monster-manifold
kind: claim
title: "No closed connected spin 24-manifold with Â(M) = 1 and Â(M; T) = 0 has a non-trivial smooth action of the monster (Gettig, November 2026): the answer to Hirzebruch's question about a monster manifold, Problem 12 of Borcherds's Problems in moonshine, is no"
---

**ESTABLISHED by citation, not refereed (2026-12-17).** This is a theorem of K. Gettig and not a result of this repository; see `moonshine-problem-12-monster-manifold-citation`.

**In plain words.** Hirzebruch hoped for a curved space of dimension 24 on which the monster moves, and whose vibrations are counted by the `j`-function. That would have been a geometric home for moonshine. A space with the right numbers exists. But the monster cannot act on it: an action of its subgroup of order `13^3` would force a certain whole number, made from the two conditions on `Â` below, to be divisible by 13, and it is not.

**The question.** F. Hirzebruch's "prize question", in F. Hirzebruch, T. Berger and R. Jung, *Manifolds and Modular Forms* (1992), p. 87; R. E. Borcherds, [*Problems in moonshine*](https://math.berkeley.edu/~reb/papers/iccm/iccm.pdf), Problem 12 (written about 2000). Is there a closed 24-dimensional spin manifold `M` with `p_1(M) = 0`, `Â(M) = 1` and `Â(M; T_C M) = 0` on which the monster acts by diffeomorphisms? Its Witten genus would be `(j - 744)Δ`.

**Statement.** Let `M` be a closed connected spin manifold of dimension 24 with `Â(M) = 1` and `Â(M; T_C M) = 0`. Then every smooth action of the monster on `M` is trivial. The condition `p_1(M) = 0` is not needed.

**Why, in five lines.**

1. The monster is simple, so a non-trivial action is faithful. Let `P` be a Sylow 13-subgroup. It has order `13^3` and is not abelian.
2. If `P` fixed a point, it would act faithfully on the tangent space. A faithful real representation of `P` has dimension at least `2 · 13 = 26`. So `P` fixes no point.
3. Gettig's main theorem: let a finite `p`-group, `p` odd, act smoothly without a common fixed point on a closed connected manifold of dimension exactly `2(p-1)`. Then for an equivariant elliptic operator `D` and a natural bundle `W`, `ind(D ⊗ W) ≡ rk(W) · ind(D)` modulo `p`.
4. Here `2(p-1) = 24`. With the Dirac operator and `W = T_C M` this gives `Â(M; T_C M) ≡ 24 · Â(M)` modulo 13.
5. So `0 ≡ 24` modulo 13, which is false.

**Without the action** such a manifold exists: M. Mahowald and M. Hopkins, *The structure of 24 dimensional manifolds having normal bundles which lift to BO[8]*, Contemp. Math. 293 (2002), 89-110, [doi:10.1090/conm/293/04944](https://doi.org/10.1090/conm/293/04944). A weak form by rational surgery is due to A. Milivojević ([PDF](https://www.math.uwaterloo.ca/~amilivoj/rationalHirzebruchmanifold.pdf)). F. Han and R. Huang, [arXiv:2110.11022](https://arxiv.org/abs/2110.11022) (Pacific J. Math. 328, 2024), show that the elliptic genus determines the string cobordism class in dimension 24.

## What this does not decide

* **Manifolds that are not connected.** There a non-trivial action alone means little, since the monster can act on other components. The sensible question is: *is there a closed string 24-manifold, connected or not, with an action of the monster, whose equivariant Witten genus at each element `g` is the McKay-Thompson series `T_g` times `Δ`?* We found no answer.
* **Dimension `24n` with `n > 1`.** S. Devalapurkar, [arXiv:1911.10534](https://arxiv.org/abs/1911.10534) (version 3, April 2020), Proposition 6.8, shows that some closed string manifold of dimension `24n` has Witten genus `Δ^n j_n`, where `j_n = q^{-n} + O(q)` is the image of `j - 744` under a Hecke operator. Remark 6.9 there (p. 17) says that "it seems reasonable to conjecture" that this manifold "admits an action of the monster group by diffeomorphisms". The argument above does not decide this: it needs dimension at most `2(p-1)`, and 13 is the largest prime for which the Sylow subgroup of the monster is not abelian.
* **Actions that are only continuous.** The proof uses smoothness.

---
rg: 2
id: number-of-p-groups-tame-or-arithmetic
kind: claim
root: true
title: "OPEN: for fixed n, is the number of groups of order p^n a polynomial in p on residue classes of p (Higman's PORC conjecture, 1960), or does it contain the arithmetic of arbitrary varieties over finite fields?"
---

**OPEN (looked up on 2026-12-17).** Higman's conjecture is known for `n ≤ 7`. We found no proof and no counterexample for larger `n`, and no theorem in the opposite direction for this count.

**In plain words.** Take a prime `p` and count the different groups with `p^n` elements. For small `n` the answer is a simple formula in `p`, which only needs to know the remainder of `p` modulo a fixed number. Higman guessed that this is so for every `n`. But some natural pieces of the count depend on `p` in a more irregular way, for example on whether a certain system of equations, taken from an elliptic curve, has a solution modulo `p`. Do the irregular pieces always cancel? Or can every such arithmetic pattern be found in the count of groups?

## The question

Let `f(p, n)` be the number of groups of order `p^n` up to isomorphism.

* **Tame.** G. Higman, *Enumerating p-groups* I and II, Proc. London Math. Soc. (3) 10 (1960), 24-30 and 566-582: for each `n` there is a number `N` such that `f(p, n)`, for `p` in a fixed residue class modulo `N`, is a polynomial in `p` ("polynomial on residue classes", PORC).
* **Arithmetic.** M. du Sautoy, *Counting p-groups and nilpotent groups*, Publ. Math. IHES 92 (2000), 63-112, writes `f(p, n)`, for fixed `n`, in terms of the numbers of points modulo `p` of finitely many varieties over the integers. T. Rossmann, [arXiv:2208.04646](https://arxiv.org/abs/2208.04646) (2022; Proc. Amer. Math. Soc. 153), writes that one might well suspect that this, and not the PORC conjecture, shows the true shape of the function.
* **The opposite extreme, in our wording (2026).** *Let `Y` be a scheme of finite type over the integers. Are there finitely many `n_i` and rational functions `c_i(p)` such that `#Y(F_p) = Σ c_i(p) f(p, n_i)` for almost all primes `p`?* A yes for a single elliptic curve would refute Higman's conjecture, for this reason: `p + 1 - #Y(F_p)` would be a rational function of `p` on each residue class. It is at most `2√p` in size, so it would tend to a constant and, being an integer, be constant for large `p` in each class; this happens for no elliptic curve over the rationals.

## What is known

* **Small `n`.** The conjecture holds for `n ≤ 7`. For `n = 7`: E. A. O'Brien and M. Vaughan-Lee, *The groups with order p^7 for odd prime p*, J. Algebra 292 (2005), 243-258.
* **Classes of groups for which the count is PORC, for every `n`.** Groups whose Frattini subgroup is central and elementary abelian (Higman, 1960; a new account by Vaughan-Lee, [arXiv:1808.04145](https://arxiv.org/abs/1808.04145), 2018). Groups whose Frattini subgroup is central: A. Evseev, Bull. London Math. Soc. 40 (2008), 415-431.
* **`n = 8` and `9`, in part.** The groups of order `p^8` with exponent `p`, for `p > 7`: M. Vaughan-Lee, Int. J. Group Theory 4 (2015), 25-42. The groups of order `p^8` with maximal class, for `p ≥ 11`: S. Lee and M. Vaughan-Lee, [arXiv:2109.04076](https://arxiv.org/abs/2109.04076) (2021). The groups of order `p^9` with exponent `p` and class three: Vaughan-Lee, [arXiv:1702.04898](https://arxiv.org/abs/1702.04898) (2017). All three counts are PORC. For all groups of order `p^8` we found no count.
* **Irregular pieces.** M. du Sautoy and M. Vaughan-Lee, [arXiv:1106.5530](https://arxiv.org/abs/1106.5530) (J. Algebra 361, 2012): a group `G_p` of order `p^9`, built from the elliptic curve `y² = x³ - x`, for which the number of immediate descendants of order `p^10` is not PORC. For `p = 1` modulo 12 this number depends on whether `x^4 + 6x² - 3 = 0`, `y² = x³ - x` has a solution modulo `p`, and no congruence decides that. Lower down: S. Lee, *A class of descendant p-groups of order p^9 and Higman's PORC conjecture*, J. Algebra 468 (2016), 440-447.
* **Irregular pieces can cancel.** In the count for `p^9` of arXiv:1702.04898 above, single groups of order `p^8` have a number of descendants that is not PORC, and the total is PORC all the same. So the example of 2012 does not by itself refute the conjecture; its authors write that it has an impact on it.
* **A neighbouring count is as wild as possible.** Rossmann's Theorem A, in the paper above: for every scheme `Y` of finite type over the integers and every `m`, the numbers `#Y(F_q)` modulo `q^m` can be written, uniformly in `q`, through the numbers of conjugacy classes of finitely many unipotent groups over `F_q` and Laurent polynomials in `q`. It rests on a theorem of P. Belkale and P. Brosnan. Rossmann says that this is no step towards the PORC conjecture in either direction.

**A precise first step.** *Is `f(p, 8)`, or `f(p, 9)`, or `f(p, 10)` PORC?*

**What we read.** The introductions of arXiv:1106.5530 and arXiv:2208.04646; the abstracts of arXiv:1808.04145 and arXiv:1702.04898; the others as quoted there or from their records.

## Attempts

None yet that reached a result.

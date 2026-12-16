---
rg: 2
id: flat-contracting-groups-have-equal-exponents
kind: claim
title: "Contraction coefficients and asymptotic moduli agree, eta_p = theta_p for all p >= 1, for every virtually abelian contracting group and for every virtually nilpotent one that is transitive on all levels"
distinct_from:
  contracting-group-that-is-not-amenable: "There the two sequences differ, with a gap that reaches up to p = 2. Here are classes of groups for which they agree."
---

**The question.** Let `G` be a contracting self-similar group with alphabet `X`, `D = |X|`. Nekrashevych ([arXiv:2610.19260v1](https://arxiv.org/abs/2610.19260v1)) compares two sequences of numbers. The *contraction coefficient* `eta_p` measures how much shorter the sections of long elements are, in the `l^p` norm over all words of length `n`. The *asymptotic modulus* `theta_p` is geometry of the limit space. The infimum of all `p` with `theta_p < 1` is the Ahlfors-regular conformal dimension `c.dim` of the limit space, the infimum of all `p` with `eta_p < 1` is called `l.dim`. He proves `eta_p <= theta_p` and calls it "an interesting problem to determine for which groups the inequality (4) is in fact an equality".

**Theorem.** Let `G` be an infinite, finitely generated contracting group, not necessarily faithful.

1. *Let `G` be virtually abelian.* Then `eta_p = theta_p` for all `p` with `1 <= p <= infinity`, and `l.dim = c.dim`. There are a Euclidean space `R^d` and matrices `A_x`, one for each letter `x`, with

       eta_p  =  theta_p  =  lim over n of ( sum over x_1,...,x_n of ||A_(x_n) ... A_(x_1)||^p )^(1/(np))        (p finite).

2. *Let `G` be virtually nilpotent and transitive on `X^n` for every `n`, and `D >= 2`.* Then `eta_p = theta_p = D^(1/p) eta_infinity` for all `p >= 1`. So `l.dim = c.dim = u.dim = log D / (- log eta_infinity)`, where `u.dim` is the infimum of the dimensions of the uniform metrics on the limit space.

**What it says.** For virtually abelian groups the conformal dimension of the limit space can be computed from finitely many matrices: it is the `p` at which the sum of the `p`-th powers of the norms of all products neither grows nor shrinks exponentially. The limit in item 1 is `D^(1/p)` times the `p`-radius of the matrices, a known number in the theory of joint spectral radii (Protasov, [*The generalized joint spectral radius. A geometric approach*](https://m.mathnet.ru/eng/im161); excerpt). In item 1 no transitivity is needed. But then `u.dim` can be larger:

**Example 1.** `G = Z` with five letters: it acts on two of them as the odometer with base 2 and on three as the odometer with base 3. The matrices are the numbers 1/2 (twice) and 1/3 (three times). So `eta_p^p = theta_p^p = 2^(1-p) + 3^(1-p)`, and `l.dim = c.dim = 1.788...`, but `u.dim = log 5/log 2 = 2.32...`. So "transitive on all levels" cannot be left out in item 2, and also not in Corollary 7.9 of Nekrashevych's paper, which gives `l.dim = c.dim = u.dim` for abelian groups that are transitive on all levels. (The introduction there says it for all abelian contracting groups.)

**Example 2,** transitive on the letters. `G = Z^2 x| C_2`, where `C_2` exchanges the coordinates. The subgroup `2Z x 3Z` has index 12, and `(a, b) -> (a/2, b/3)` maps it onto `Z^2`. For the self-similar action of degree 12 that belongs to this map six letters have the matrix `diag(1/2, 1/3)`, and six have this matrix times the exchange. Here `eta_p^p = theta_p^p = 6 (2^(-p) + 3^(-p))`, so `l.dim = c.dim = 2.96...` and `u.dim = log 12/log 2 = 3.58...`. This group has two orbits on the words of length 2.

**Why.** *Item 1.* The group acts on `R^d` by isometries, and every letter `x` gives an affine map `beta_x` of `R^d` that intertwines `g` and its section `g|x`. A path in the graph of the action on `X^n` becomes a chain of points in `R^d`. A step with the generator `s` at the word `v` has length `|A_v u_s|` with a fixed vector `u_s`, and an essential path must cover a fixed distance. So these lengths are an admissible function for the modulus. The sum of their `p`-th powers is what `eta_p` sees for long elements in the direction `u_s`. *Item 2.* In a nilpotent group conjugation by a fixed element changes a long element `g` only by a factor of length `o(l(g))`. So on a fixed share of all words of length `n` the sections of `g` are almost as long as the longest one, and this gives the largest value that `theta_p` can have.

**What was known.** The upper bound for `theta_p` in item 1 is a special case of Proposition 6.6 in Nekrashevych's *Polytopal substitutions and conformal dimension* ([arXiv:2610.31530v1](https://arxiv.org/abs/2610.31530v1)), with the same admissible function. In arXiv:2610.19260v1, Proposition 7.8 proves `eta_p = theta_p = D^(1/p) eta_infinity` for every group that is transitive on all levels and has an infinite self-similar subgroup in its center with the same `eta_infinity`. So it holds for all abelian groups that are transitive on all levels (Corollary 7.9). Our proof of item 2 extends that proof: there an element commutes with the elements that carry one word to another, here it almost does. Theorem 7.12 gives `l.dim = c.dim = u.dim` for groups with an undistorted self-similar subgroup that has `l.dim = u.dim` and the same `eta_infinity`. Example 5.8 has `eta_p = theta_p` for the group of `z^2 - 1`. New here, as far as we know: the affine maps for every virtually abelian group, the lower bound for `eta_p` in item 1, and item 2 beyond these cases.

**For comparison.**

- Equality fails for Grigorchuk's group (`eta_1 < 1 = theta_1`, same paper), and for our groups that are not amenable: `eta_p < 1 <= theta_p` for all `p` between `log2 3` and 2.
- `l.dim = c.dim = 1` for every faithful contracting group of exponential growth whose limit space has conformal dimension 1. For `l.dim < 1` implies subexponential growth for faithful groups (same paper, Section 5.2). This says nothing about `eta_p = theta_p` for `p > 1`.

**What stays open.** Virtually nilpotent groups that are neither virtually abelian nor transitive on all levels. There the maps are endomorphisms of a nilpotent Lie group composed with translations. They may not respect one common grading, and the lengths of the steps in deeper layers shrink too slowly for the argument in item 1. We expect equality there too, but have no proof. We do not have a condition that decides the question for all contracting groups.

**Status.** Proved in `flat-contracting-groups-have-equal-exponents-proof`. A separate reader (an agent, not a person) checked every step by hand and tested the affine maps and the path lengths of item 1 with exact fractions on a group with a finite normal subgroup, three orbits of letters and a singular matrix. The reader found no error in the theorem. The reader also found that item 2 holds with "virtually nilpotent" (the first version asked for more), the argument for the dimensions, Example 1, and the overlap with the two papers. The changed parts were read a second time; the last small changes of wording after that were not. No human expert has read this, and there is no formal proof. On 2026-12-16 we read the relevant sections of the two papers and made six web searches (excerpts), which showed no earlier proof.

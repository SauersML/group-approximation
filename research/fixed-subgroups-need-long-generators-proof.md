---
rg: 2
id: fixed-subgroups-need-long-generators-proof
kind: route
title: "A telescoping product, and exponent sums that must all agree"
target: fixed-subgroups-need-long-generators
requires: []
---
This is the proof of the [note of 28 August 2026](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/08/kourovka_14_23_uniform_counterexample.pdf) that the Kourovka Notebook credits to O. Kharlampovich, in our words.

Let `r ≥ 3`, and let `F` be the free group with basis `x_1, ..., x_r, t_1, ..., t_(r-1)`. Define `α : F → F` by `α(t_i) = t_i` and

- `α(x_1) = x_1 t_1`,
- `α(x_i) = t_(i-1)^-1 x_i t_i` for `2 ≤ i ≤ r - 1`,
- `α(x_r) = t_(r-1)^-1 x_r`.

It is an automorphism; its inverse fixes the `t_i` and maps `x_1` to `x_1 t_1^-1`, `x_i` to `t_(i-1) x_i t_i^-1` and `x_r` to `t_(r-1) x_r`. We have `||α|| = 3`, because `r ≥ 3`.

**A fixed element.** Let `w = x_1 x_2 ... x_r`. In `α(w)` all the letters `t_i` cancel, so `α(w) = w`.

**A condition for fixed elements.** For `g ∈ F` let `c_i(g)` be the sum of the exponents of `x_i` in `g`. In the abelianization of `F`, written additively,

`α(g) - g = Σ_(j=1)^(r-1) (c_j(g) - c_(j+1)(g)) t_j`.

If `α(g) = g`, then all coefficients are 0, so `c_1(g) = c_2(g) = ... = c_r(g)`. Call this number `λ(g)`. The map `λ : Fix(α) → Z` is a homomorphism, and `λ(w) = 1`.

**Conclusion.** Let `T` be a set that generates `Fix(α)`. As `λ ≠ 0`, there is `s ∈ T` with `λ(s) ≠ 0`. Then each of the letters `x_1, ..., x_r` occurs in the reduced word of `s`, with exponent 1 or -1, at least `|λ(s)|` times. So `|s| ≥ r|λ(s)| ≥ r`. ∎

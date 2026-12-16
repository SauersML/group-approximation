---
rg: 2
id: deep-trivial-symplectic-root-words-commute
kind: claim
title: Over Z/M, a bounded word in symplectic root elements with entries deep in the ideal (q) and with value 1 commutes with root elements by a number of Chevalley relations over (q) that does not depend on M
distinct_from:
  deep-trivial-root-words-commute-boundedly: that is the same statement for SL_d; this is for Sp_2g, where long roots need a separate argument.
  thom-sl-and-sp-over-z-flexibly-p-stable: that is a stability theorem; this is an algebraic lemma that does not depend on it.
artifacts:
  - research/artifacts/ga-open/symplectic-root-words/check.py
  - research/artifacts/ga-open/symplectic-root-words/deep.py
---

**Root elements.** Let `g >= 3`. Let `omega` be the standard symplectic form on `Z^(2g)` with symplectic basis `e_1, f_1, ..., e_g, f_g`. For a symmetric tensor `B = sum b_ij v_i (x) v_j`, `b_ij = b_ji`, in the tensor square of an isotropic subgroup put `u(B)x = x + sum b_ij omega(v_j, x) v_i`. For each root `alpha` of type `C_g` fix `x_alpha(t) = u(t B_alpha)`, where, up to a fixed sign, `B_alpha = v (x) v` for a long root and `B_alpha = v (x) v' + v' (x) v` for a short root, and `v, v'` are basis vectors from different symplectic pairs. For `alpha + beta != 0` there are integers `c_ij`, depending on `alpha, beta`, with

`[x_alpha(s), x_beta(t)] = prod x_(i alpha + j beta)(c_ij s^i t^j)`,

the product over all `i, j >= 1` for which `i alpha + j beta` is a root, in a fixed order. This is an identity of polynomials in `s, t`.

**Relators.** For an ideal `I` of a commutative ring, the *Chevalley relators over `I`* are the words `X_alpha(s) X_alpha(t) X_alpha(s+t)^(-1)` and `[X_alpha(s), X_beta(t)] (prod X_(i alpha + j beta)(c_ij s^i t^j))^(-1)`, `alpha + beta != 0`, with `s, t in I`, in the free group on symbols `X_alpha(t)`, `t in I`. The *matrix value* of a word is its image under `X_alpha(t) -> x_alpha(t)`.

**Statement.** For every `g >= 3` there is `K = K(g) >= 3`, and for every `L >= 0` a constant `C(g,L)`, with the following property. Let `q, M >= 1` and `R = Z/M`. Let `w` be a word of length at most `L` in letters `X_alpha(t)^(+-1)`, `t in q^K R`, with matrix value 1 in `Sp_2g(R)`. Then for every root `gamma` and every `t in q^3 R` the word `[w, X_gamma(t)]` is, in the free group on the `X_alpha(t)` with `t in qR`, a product of at most `C(g,L)` conjugates of Chevalley relators over `qR` and their inverses.

The proof gives no explicit value for `C(g,L)`, because one part of it uses an ultraproduct.

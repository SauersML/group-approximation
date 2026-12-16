---
rg: 2
id: sln-double-is-mf-in-no-finite-schatten-class
kind: claim
title: For n at least 4 the double of SL_n(Z[1/p]) along SL_n(Z) is finitely presented and MF but not Schatten-q approximated for any finite q
distinct_from:
  kt-doubles-are-mf-but-not-hyperlinear: that separates MF from hyperlinear; this separates MF from every unnormalized Schatten class of finite exponent, with a finitely presented arithmetic witness.
  symmetric-double-weak-mf: that is the positive half used here, for all doubles of residually finite groups.
---

Let `n >= 4`, `p` prime and `D = SL_n(Z[1/p]) *_(SL_n(Z)) SL_n(Z[1/p])`. Then:

- `D` is finitely presented and MF (operator norm, matrix corona convention);
- for every `0 < q < infinity`, `D` is not approximated in the unnormalized Schatten `q`-norm. For `1 < q < infinity` the
  whole kernel of the fold map `D -> SL_n(Z[1/p])` is invisible, a free group of infinite rank.

**Trust.** That `D` is MF rests on `symmetric-double-weak-mf`, and so on Theorem 10 of Shulman, arXiv:2603.13564, a preprint of
2026. The second item does not use it.

So the operator norm is not a limit case of the finite Schatten exponents: MF is not contained in the union of the
Schatten classes with finite exponent.

**Literature, searched 2026-12-15.** Groups outside every class `1 < q < infinity` are due to Lubotzky and Oppenheim
(arXiv:1807.06790), `q = 2` to De Chiffre, Glebsky, Lubotzky and Thom (arXiv:1711.10238), `q = 1` to Bachner, Dogon and
Lubotzky (arXiv:2508.17392). I found no statement separating MF from these classes. This was a short search.

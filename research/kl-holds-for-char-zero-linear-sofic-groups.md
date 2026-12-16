---
rg: 2
id: kl-holds-for-char-zero-linear-sofic-groups
kind: claim
title: The Kervaire--Laudenbach conjecture holds for groups that are linear sofic over a field of characteristic zero
distinct_from:
  kervaire-laudenbach-holds-for-linear-sofic-groups: that allows every field; this is the characteristic-zero case, the only one where the amplified-roots transfer can still apply.
  kervaire-laudenbach-holds-for-hyperlinear: that is the unitary Hilbert--Schmidt class; this is the rank-metric class over characteristic-zero fields, not known to be contained in it.
artifacts:
  - research/artifacts/ideas-nonhyperlinear-2026-09-13.md
---

**ESTABLISHED (2026-12-16)** through `kl-char-zero-linear-sofic-via-nonsingular-systems`, from OpenAI's theorem on nonsingular systems (5 October 2026). The text below was written while this was open.

If `G` is `F`-linear sofic for a field `F` of characteristic `0` and
`w` in `G * <t>` has nonzero exponent sum in `t`, then `G --> (G * <t>)/<<w>>`
is injective.

Route: `kl-char-zero-linear-sofic-via-amplified-roots`, waiting on
`amplified-algebraic-roots-in-characteristic-zero`.

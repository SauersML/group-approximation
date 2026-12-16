---
rg: 2
id: hill-arithmetic-groups-have-persistent-extensions
kind: claim
title: In a simple simply connected Q-group of positive real rank with finite congruence kernel, every arithmetic group has, for every n, a finite-index subgroup with a central extension by Z/n all of whose finite-index subgroups contain Z/n (Hill)
distinct_from:
  sl3z-level-three-fails-degree-two-goodness: that finds such an extension over the level-three subgroup of SL_3(Z) for all large n, by a Betti number count; this is Hill's published theorem, for every n and every group in his class, over a subgroup that he does not name.
  finite-central-extension-rf-iff-virtually-splits: that is the general criterion; this is an existence theorem.
---

**Statement (Hill, Theorem 2).** Let `G` be a simple algebraic group over `Q` that is algebraically simply connected, has positive real rank and has finite congruence kernel. Let `Gamma` be an arithmetic subgroup of `G(Q)`. For every positive integer `n` there are a subgroup `Upsilon` of finite index in `Gamma` and a central extension

`1 -> Z/n -> E -> Upsilon -> 1`

such that every subgroup of finite index in `E` contains `Z/n`. In particular `E` is not residually finite if `n >= 2`.

**Source.** Richard M. Hill, *Non-residually finite extensions of arithmetic groups*, Research in Number Theory 5:2 (2019), https://arxiv.org/abs/1807.11449, Theorem 2; the standing hypotheses are (1) to (3) at the start of its Section 2.

**Groups covered.** His Table 1 includes `SL_n` over `Q` for `n >= 3`, `Sp_2n` over `Q` for `n >= 2` and `Spin(r,s)` for `r >= s >= 3`. For `SL_n`, `n >= 3`, the congruence kernel is trivial (Bass, Milnor and Serre; Mennicke).

**What it does not say.** `Upsilon` may depend on `n`, and no cocycle is written down.

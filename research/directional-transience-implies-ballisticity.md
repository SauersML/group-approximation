---
rg: 2
id: directional-transience-implies-ballisticity
kind: claim
title: "For a uniformly elliptic nearest-neighbour walk in an iid random environment on Z^d, d >= 2, almost sure transience in a direction implies positive speed in it (OpenAI)"
distinct_from:
  directional-escape-zero-one-dependent-environment: "that page says that escape in a direction has probability 0 or 1; this one says that escape with probability 1 has positive speed"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Directional transience implies ballisticity*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Directional-transience-implies-ballisticity-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** Let `d >= 2`. Give every point of `Z^d` a random row of probabilities for the steps to its `2d` neighbours, such that the rows are independent with one common law and all probabilities are at least a fixed `κ > 0`. Let `X_n` be the walk from 0 in this environment, and let `ℓ` be a unit vector such that `X_n · ℓ -> +∞` with probability 1, averaged over the environment. Then there is a fixed vector `v` with `v · ℓ > 0` such that `X_n / n -> v` with probability 1.

**In dimension at least three, positive probability is enough.** Corollary 1.2 of the paper: if `d >= 3` and `X_n · ℓ -> +∞` has positive probability for one `ℓ ≠ 0`, then the same conclusion holds, and the unit vectors `u` for which `X_n · u -> +∞` has positive probability are exactly those with `v · u > 0`; for them the probability is 1. This uses the zero-one law of OpenAI for independent rows (*A directional zero–one law under strict ellipticity*, Theorem 1.1), which is named on `directional-escape-zero-one-dependent-environment`.

**The question it answers.** The ballisticity conjecture, in the form of Fribergh and Kious (their Conjecture 1.1). In dimension one the statement is false: there a transient walk can have speed zero (Solomon). In higher dimensions positive speed was known under stronger conditions on how the walk leaves boxes or slabs, for example by Sznitman and by Berger, Drewitz and Ramírez.

**What it gives us.** No page of ours uses the theorem yet.

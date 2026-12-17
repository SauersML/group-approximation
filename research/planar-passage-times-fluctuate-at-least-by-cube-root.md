---
rg: 2
id: planar-passage-times-fluctuate-at-least-by-cube-root
kind: claim
title: "Reported: in the plane, with an isotropic random density of bounded values and finite range that has one favourable crossing, the variance of the cheapest cost of travel over distance n is at least a constant times n^(2/3) (draft in the repository FPP-fluctuations, December 2026, without a Lean proof)"
---

**A result of others, and what we need from it.** The text is *A matching fluctuation lower bound for a planar scalar metric*, file [`separating.tex`](https://github.com/scottnarmstrong/FPP-fluctuations/blob/b2064d14d9cbde80b6406c311108ebe90cc466c4/research/archive/20261213T021053Z/separating.tex) in the archive of the repository [FPP-fluctuations](https://github.com/scottnarmstrong/FPP-fluctuations) of S. Armstrong, 13 December 2026. It calls itself a research draft and a proposed proof for checking. According to its [README](https://github.com/scottnarmstrong/FPP-fluctuations/blob/b2064d14d9cbde80b6406c311108ebe90cc466c4/README.md) (version of 14 December 2026, the one used here), all mathematical results there were obtained by Astra 6.3 in one AI research session on 12 and 13 December 2026; S. Armstrong published the repository and directed the Lean work. **This draft has no Lean proof.** By its own account it continues the argument with two sources of `planar-passage-times-fluctuate-at-most-by-cube-root`, works in the setting of S. Armstrong and A. Bou-Rabee ([arXiv:2610.42124](https://arxiv.org/abs/2610.42124)), and moves one source away from the other as in a parallel draft for the lattice. Nothing on this page is ours.

**In plain words.** Every spot of the plane has a random price for walking over it. The price of the cheapest trip over a distance `n` changes from map to map by at most about `n^(1/3)`. This text says that it also changes by at least that much, if the prices are random enough that somewhere a cheap crossing can occur.

**Statement.** Let the density be a function of white noise or of a Poisson process that depends only on the noise within distance 1, bounded above and below, with a law that does not change under translations and rotations. Let `T_n` be the smallest cost of a trip over distance `n`. Suppose that on one fixed scale, with positive probability, a crossing inside a strip is strictly cheaper than the mean cost per length (condition (S) there). Then there are `c, C > 0` with `c n^(2/3) <= Var T_n <= C n^(2/3)` for all large `n`.

**What else is used here.** `planar-road-nets-have-exponents-one-third-two-thirds` carries the *proofs* of Sections 1 to 6 over to road networks, which are not in the class above. For this the text itself has to be right, not only its theorem. The last section, on general lengths, is not used.

**Status (2026-12-17).** Reported. Two of our AI agents read the parts that are used; one of them checked the lemmas of these sections line by line, first as they are written there. They found no error. No human expert has looked at it for us.

---
rg: 2
id: planar-passage-times-fluctuate-at-most-by-cube-root
kind: claim
title: "Reported: in the plane, with an isotropic random density of bounded values and finite range, the cheapest cost of travel over distance s fluctuates by at most a constant times s^(1/3) (repository FPP-fluctuations, December 2026, with a Lean proof there)"
---

**A result of others, and what we need from it.** The text is [*Two sources and the fluctuation scale in planar first-passage percolation*](https://github.com/scottnarmstrong/FPP-fluctuations/blob/b2064d14d9cbde80b6406c311108ebe90cc466c4/paper/growth.tex), file `paper/growth.tex` in the repository [FPP-fluctuations](https://github.com/scottnarmstrong/FPP-fluctuations) of S. Armstrong, December 2026. According to its [README](https://github.com/scottnarmstrong/FPP-fluctuations/blob/b2064d14d9cbde80b6406c311108ebe90cc466c4/README.md) (version of 14 December 2026, the one used here), all mathematical results there were obtained by Astra 6.3 in one AI research session on 12 and 13 December 2026; S. Armstrong published the repository and directed the Lean work. It reports a Lean proof of the main theorem. It builds on work of S. Armstrong and A. Bou-Rabee, [arXiv:2610.42124](https://arxiv.org/abs/2610.42124). Nothing on this page is ours.

**In plain words.** Every spot of the plane has a random price for walking over it. The prices lie between two fixed bounds, do not prefer any direction, and are independent for spots that are far apart. How much does the price of the cheapest trip over a distance `s` change from map to map? At most by about `s^(1/3)`.

**Statement.** Let the density be a function of a Poisson process that depends only on the points within distance 1, bounded above and below, with a law that does not change under translations and rotations. Let `T_s` be the smallest cost of a trip over distance `s`, and `mu = lim E T_s / s`. Then there is `C` with `E exp( (|T_s - mu s| / (C s^(1/3)))^(3/2) ) <= 2` for all `s >= 1`.

**What else is used here.** `planar-road-nets-fluctuate-at-most-by-cube-root` and `planar-road-nets-have-exponents-one-third-two-thirds` do not use the theorem alone. They carry the *proofs* of the lemmas in that text over to road networks, which are not in the class above. For this the text itself has to be right, not only its main theorem. So a page that requires this one is as reliable as that text.

**Status (2026-12-17).** Reported. One of our AI agents has refereed the text in one reading and found no error in any statement that the two pages on road networks use. A second one has read all of it and found no error, without recomputing every constant. Not checked: the Lean proof, details of measurability, the papers that the text cites, and its last section. No human expert has looked at it for us.

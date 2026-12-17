---
rg: 2
id: planar-passage-times-fluctuate-like-the-cube-root
kind: claim
title: "Reported: travel times across the square lattice with independent random edge weights fluctuate like the cube root of the distance, in every direction and for general weights, and the limit shape has positive curvature (Armstrong's repository, in Lean)"
---

**REPORTED, not refereed, and not ours.** The result is from S. Armstrong's repository of December 2026, with a proof in Lean. This page has no route on purpose: we know of no check by anybody independent. When there is one, a citation can be added.

**In plain words.** Give every street of an endless square grid a random travel time. The fastest trip between two points at distance `n` then varies from one city to the next by about `n^(1/3)`, whatever the law of the travel times, within wide limits. The same model describes a growing colony, a burning edge and a stain that only spreads.

**The model.** The edges of `Z^2` carry independent weights `τ_e >= 0` with the same law `ν`. `T(0,z)` is the smallest total weight of a walk from `0` to `z`, and `μ(z)` is the limit of `T(0,kz)/k`. Let `m` be the smallest value in the support of `ν`. Assume

- `E exp(b τ_e)` is finite for some `b > 0`;
- if `m = 0`, then `ν({0}) < 1/2`; if `m > 0`, then `ν({m})` is less than the critical probability of oriented bond percolation on `Z^2`.

**Theorem.** There are constants `c, C > 0`, which depend only on `ν`, such that for every `z ≠ 0` in `Z^2`

    c |z|^(1/3) <= sd T(0,z) <= C |z|^(1/3),        c |z|^(1/3) <= E T(0,z) - μ(z) <= C |z|^(1/3),

and `P( |T(0,z) - μ(z)| > C v^2 |z|^(1/3) ) <= e^(-v)` for every `v >= 1`. The boundary of the limit shape is twice continuously differentiable, and its curvature is positive and Hölder continuous.

**Why the condition on the smallest value is there.** With mass `p` at 1 and `1 - p` at 2, where `p < 1` is above the oriented threshold, the limit shape has a flat edge, and in the diagonal direction the variance stays bounded.

**What it does not say.** It gives the order of the fluctuations, not their law. That the law is the one of Tracy and Widom, and that the whole field converges to the directed landscape, is claimed in other texts; see `order-preserving-growth-has-one-law`.

## How far to trust it

**Source.** S. Armstrong, *FPP-fluctuations*, https://github.com/scottnarmstrong/FPP-fluctuations, with the paper *Fluctuations and curvature in planar first-passage percolation*, December 2026; commit `b2064d14d9cbde80b6406c311108ebe90cc466c4` (14 December 2026), the root theorems A-P1 to A-P4 in `lean/FPPFluctuations/Frozen/Curvature/`. The paper is `paper/planar/planar.tex` there, *Fluctuations and curvature in planar first-passage percolation*, Theorem A.

**Which theorem is which.** A-P1 is the size of the standard deviation and of the error of the mean, A-P2 the tail bound, A-P3 and A-P4 the curvature.

**Status of the source (checked 2026-12-16).** Not refereed. The repository says: the mathematics was found by the AI model Astra 6.3 on 12 and 13 December 2026; the Lean code was written and audited by AI agents; Armstrong directed the work and approved each formal statement. It reports a clean build without `sorry`, only the three standard axioms, and a comparison with self-contained statements (`lean/Comparator/`) by Lean's kernel and two independent kernels.

**What we checked.** The formal statements of A-P1, A-P2 and A-P3, and the self-contained version of A-P1 with all its definitions, were read and say what this page says. The introduction of the paper was read. We did **not** build the Lean code, the repository has no public build log on GitHub, and we did not read the proof. A-P4 is quoted from the description in the repository.

**Credit.** The exponent 1/3 belongs to the theory of M. Kardar, G. Parisi and Y.-C. Zhang (1986). The rest is as the paper gives it. Before this, for such weights, the variance was known to be at least of order `log n` (C. Newman and M. Piza) and at most of order `n / log n` (M. Damron, J. Hanson and P. Sosoe). For models with rotational symmetry there were power improvements by R. Basu, V. Sidoravicius and A. Sly, and by Armstrong and A. Bou-Rabee, whose independent strips are the starting point of the proof.

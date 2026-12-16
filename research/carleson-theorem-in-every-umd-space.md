---
rg: 2
id: carleson-theorem-in-every-umd-space
kind: claim
title: "For every UMD space X and p > 1 the Fourier series of every L^p function with values in X converges almost everywhere (Di Plinio)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Francesco Di Plinio, [*Carleson's theorem in every UMD space*](https://arxiv.org/abs/2612.09966), arXiv 2612.09966v1, 6 December 2026, Theorem A and Corollary A.1.

**Statement.** A Banach space `X` is a UMD space if martingale differences in `L^p(X)` are unconditional; equivalently, the Hilbert transform is bounded on `L^p` functions with values in `X`. Let `X` be a complex UMD space and `1 < p < ∞`. The maximal Carleson operator is bounded from `L^p(R; X)` to `L^p(R)`, and the Fourier series of every `f` in `L^p(T; X)` converges to `f` almost everywhere in the norm of `X`.

**The question it answers.** It answers a question of Rubio de Francia, who had it for UMD Banach lattices. Hytönen and Lacey had it for interpolation spaces between a UMD space and a Hilbert space. Chang, Jiao, Osękowski and Wu proved the analogue for Walsh series in every UMD space (arXiv 2611.40923) and announced the trigonometric case.

**What it gives us.** Not every UMD space is such an interpolation space: `kalton-peck-space-is-not-an-intermediate-umd-space`.

---
rg: 2
id: complex-illumination-conjectures-are-false
kind: claim
title: "Some complex convex body in C^2 has fractional illumination number 9/2, more than the bidisc with 4 (Schejter)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Alon Schejter, [*Counterexamples to the complex illumination conjectures*](https://arxiv.org/abs/2612.09159), arXiv 2612.09159v2, 8 December 2026, Theorem 1.

**Statement.** Let `ω = exp(2πi/3)`, let `D` be the closed unit disc in `C`, and let `K` be the convex hull in `C^2` of the three discs `D (ω^j, ω^(-j))`, `j = 0, 1, 2`. The fractional illumination number of `K` is `9/2`, while that of `D^2` is 4. For `m ≥ 1` the body `K × D^m` in `C^(m+2)` has fractional illumination number `(9/2) 2^m` and illumination number at least `9 · 2^m - 4`; for `m = 2` this is 32, while 31 directions illuminate `D^4`.

**The question it answers.** Rotem, Schejter and Slomka had conjectured that among convex bodies in `C^n` that are invariant under multiplication by complex numbers of modulus one the polydisc maximizes both numbers. In `C^2` seven directions always suffice, so there the bound for the illumination number itself is true.

**What it gives us.** For real convex bodies the analogous fractional bound holds: see `op-hadwiger-fractional-bound`. The counterexamples do not touch the real conjecture.

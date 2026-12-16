---
rg: 2
id: fourier-series-in-l-log-l-converge-ae
kind: claim
title: "The symmetric Fourier partial sums of every function in L log L on the circle converge to it almost everywhere (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Almost-everywhere Fourier convergence in L log L*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Almost-everywhere-Fourier-convergence-in-L-log-L-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** Let `f` be a measurable complex function on the circle `R/2πZ` with finite integral of `|f| log(2 + |f|)`. Then for almost every `x` the sums of `f^(k) e^{ikx}` over `|k| <= N` converge to `f(x)` as `N -> ∞` through all integers.

**The question it answers.** How far below `L^2` almost everywhere convergence reaches. Carleson proved it for `L^2` and Hunt for `L^p`, `p > 1`; Kolmogorov showed that it fails in `L^1`. Between these it was known for `L log L log log log L` (Antonov) and for a larger space that Arias de Reyna introduced.

**What it gives us.** No page of ours uses the theorem yet.

**What it leaves open.** Whether some larger class between `L log L` and `L^1` is enough.

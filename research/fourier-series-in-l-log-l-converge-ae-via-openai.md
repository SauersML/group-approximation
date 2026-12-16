---
rg: 2
id: fourier-series-in-l-log-l-converge-ae-via-openai
kind: route
title: "OpenAI: almost-everywhere convergence of Fourier series in L log L along all partial sums"
target: fourier-series-in-l-log-l-converge-ae
requires: []
---

**By citation.** OpenAI, [*Almost-everywhere Fourier convergence in L log L*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Almost-everywhere-Fourier-convergence-in-L-log-L-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1: "For every complex-valued `f ∈ L log L(T)`, there is a measurable set `N_f` of measure zero such that `lim_{N→∞} S_N f(x) = f(x)` (`x ∈ T ∖ N_f`). The limit is along the full sequence `N = 0, 1, 2, ...`."

**Lean.** OpenAI's list of formal proofs names a Lean proof of this theorem ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/075.md), statement file `FourierLLogL.lean`). We did not run it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.

---
rg: 2
id: van-der-waerden-numbers-grow-superexponentially-via-openai
kind: route
title: "OpenAI: a lower bound for van der Waerden numbers that is uniform in the number of colours"
target: van-der-waerden-numbers-grow-superexponentially
requires: []
---

**By citation.** OpenAI, [*Quantitative Superexponential Bounds for van der Waerden Numbers*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Quantitative-Superexponential-Bounds-for-van-der-Waerden-Numbers-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1: "There is an absolute integer `K_0` such that, for every integer `k ≥ K_0` and every integer `r ≥ 2`, `W_r(k) > k^{ck⌊log_2 r⌋}`, `c = 10^{−5}`. In particular, for each fixed `r ≥ 2`, `lim_{k→∞} W_r(k)^{1/k} = ∞`."

**Lean.** OpenAI's list of formal proofs names a Lean proof of this bound with the same constant ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/160.md), statement file `QuantitativeVanDerWaerden.lean`). We did not run it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.

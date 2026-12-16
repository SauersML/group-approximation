---
rg: 2
id: sk-heat-bath-dynamics-mixing-by-temperature-via-openai
kind: route
title: "OpenAI: Glauber dynamics of the Sherrington-Kirkpatrick model above, at and below the critical temperature"
target: sk-heat-bath-dynamics-mixing-by-temperature
requires: []
---

**By citation.** OpenAI, [*Cutoff throughout the high-temperature Sherrington–Kirkpatrick phase*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Cutoff-throughout-the-high-temperature-Sherrington-Kirkpatrick-phase-September-24-2026/paper.pdf), 24 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1 of the first paper: "For every fixed `0 ≤ β < 1`, there is a deterministic `λ(β) > 0` such that, with `t_n = log n/(2λ(β))`, for every `ϵ ∈ (0, 1)`, `d_n((1 − ϵ)t_n) → 1`, `d_n((1 + ϵ)t_n) → 0`", and the same for the steps of the discrete chain with `n t_n`. "All convergences are in probability over the disorder." Theorem 1.1 of *Critical mixing in the Sherrington–Kirkpatrick model*, which is linked, like the other papers, on the page of the claim, in part: `t_{mix,J}(ε) = n^{2/3+o(1)}`, `k_{mix,J}(ε) = n^{5/3+o(1)}` for every fixed `ε` in `(0, 1/2)`.

**Lean.** OpenAI's list has a page of formal proofs on this model ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/227.md)). It covers the spectral gap for every `0 < β < 1` (`SKHighTemperature.lean`) and the lower bound from typical starts for `β > 1` (`SKBarriers.lean`). It covers less than the theorems above in two places: cutoff only for `β < 1/2`, in discrete time and without its location (`SKRatio.lean`), and at `β = 1` the lower bound `n^{2/3 - ε}` with a much weaker upper bound (`CriticalSKMixing.lean`). The paper with the upper bound for `β > 1` is not named there. We did not run these files.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statements of the five theorems, with their definitions, in the papers themselves. The proofs were not read here.

---
rg: 2
id: diluted-spin-glass-pressure-is-mezard-parisi-via-openai
kind: route
title: "OpenAI: the Mezard-Parisi formula for diluted spin glasses"
target: diluted-spin-glass-pressure-is-mezard-parisi
requires: []
---

**By citation.** OpenAI, [*The Mézard–Parisi formula for diluted spin glasses*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Mezard-Parisi-formula-for-diluted-spin-glasses-September-23-2026/paper.pdf), 23 September 2026, Theorem 2.1.

**The theorem in the source.** Theorem 2.1: "Under (2.1)–(2.4), the thermodynamic limit exists and `lim_{N→∞} F_N = inf_{r≥0} Φ_r`." Here (2.1)–(2.4) are the hypotheses stated on the page of the claim, `F_N` is the expected logarithm of the partition function divided by `N`, and `Φ_r` is the infimum of the functional over the trial laws with `r` levels.

**Lean.** OpenAI's list of formal proofs names a Lean proof of the theorem ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/221.md), statement file `DilutedSpin.lean`). We did not run it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.

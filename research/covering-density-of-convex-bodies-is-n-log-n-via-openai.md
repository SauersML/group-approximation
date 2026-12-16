---
rg: 2
id: covering-density-of-convex-bodies-is-n-log-n-via-openai
kind: route
title: "OpenAI: translative covering densities of order n log n, and a single-lattice bound of the same order"
target: covering-density-of-convex-bodies-is-n-log-n
requires: []
---

**By citation.** OpenAI, [*Translative covering densities of order n log n*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Translative-covering-densities-of-order-n-log-n-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1, for the bound from below. The bound from above is Theorem 1.1 of a second paper: OpenAI, [*A single-lattice covering bound of order n log n*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-single-lattice-covering-bound-of-order-n-log-n-September-23-2026/paper.pdf), 23 September 2026.

**The theorem in the source.** Theorem 1.1 of the first paper: "There are absolute constants `c > 0` and `n_0` such that, for every integer `n ≥ n_0`, some centrally symmetric convex body `K_n ⊂ R^n` satisfies `θ_T(K_n) > c n log n`." Theorem 1.1 of the second: "There is an absolute constant `C > 0` such that, for every integer `n ≥ 2` and every convex body `K ⊂ R^n`, one full-rank lattice `Λ` satisfies `K + Λ = R^n`, `vol_n(K)/det Λ ≤ C n log n`."

**Lean.** OpenAI's list of formal proofs names Lean proofs of both theorems ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/092.md), statement files `CoveringDensity.lean` and `SingleLatticeCovering.lean`). We did not run them.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statements of both theorems, with their definitions, in the papers themselves. The proofs were not read here.

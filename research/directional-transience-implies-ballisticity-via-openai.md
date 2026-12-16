---
rg: 2
id: directional-transience-implies-ballisticity-via-openai
kind: route
title: "OpenAI: directional transience implies ballisticity"
target: directional-transience-implies-ballisticity
requires: []
---

**By citation.** OpenAI, [*Directional transience implies ballisticity*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Directional-transience-implies-ballisticity-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1: "Let `d ≥ 2` and let `P = ν^{⊗Z^d}` be an iid law of nearest-neighbor transition rows satisfying uniform ellipticity. If `ℓ ∈ S^{d−1}` and `P_0(A_ℓ) = 1`, then there exists a deterministic vector `v = v(ν) ∈ R^d` such that `v · ℓ > 0`, `P_0(lim X_n/n = v) = 1`." Here `A_ℓ` is the event `X_n · ℓ → +∞`.

**Lean.** OpenAI's list of formal proofs names Lean proofs of the theorem and of Corollary 1.2 ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/220.md), statement files `DirectionalBallisticity.lean` and `VelocityHemisphere.lean`). We did not run them.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here. Corollary 1.2 and its short proof were read too.

---
rg: 2
id: p-equals-w-for-fixed-determinant-in-every-rank-via-openai
kind: route
title: "OpenAI: P = W for fixed determinant in composite rank; with the prime ranks of Maulik and Shen this is every rank"
target: p-equals-w-for-fixed-determinant-in-every-rank
requires: []
---

**By citation.** OpenAI, [*P=W in composite rank for fixed determinant*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/P-equals-W-in-composite-rank-for-fixed-determinant-September-24-2026/P-equals-W-in-composite-rank-for-fixed-determinant-September-24-2026.pdf), 24 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1: "For every smooth projective complex curve `C` of genus `g ≥ 2`, every composite integer `n ≥ 4`, every integer `d` with `gcd(n, d) = 1`, and every `L ∈ Pic^d(C)`, one has `P_k H^m(X_B, Q) = W_{2k} H^m(X_B, Q) = W_{2k+1} H^m(X_B, Q)` for all `m, k ≥ 0`."

**Why this is the target.** The theorem is for composite rank. The paper says: "Combining Theorem 1.1 with the established prime-rank cases [MS24, Theorem 0.3] resolves the smooth coprime fixed-determinant, trace-free P = W conjecture in every rank `n ≥ 2`." Here MS24 is a paper of Maulik and Shen, which we did not open.

**Lean.** OpenAI's list names no Lean proof of this result (looked up on 2026-12-16).

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.

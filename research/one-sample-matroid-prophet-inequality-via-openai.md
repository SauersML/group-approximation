---
rg: 2
id: one-sample-matroid-prophet-inequality-via-openai
kind: route
title: "OpenAI: one sample suffices for matroid prophet inequalities against an almighty adversary"
target: one-sample-matroid-prophet-inequality
requires: []
---

**By citation.** OpenAI, [*One Sample Suffices for Matroid Prophet Inequalities against an Almighty Adversary*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/One-Sample-Suffices-for-Matroid-Prophet-Inequalities-against-an-Almighty-Adversary-September-23-2026/final.pdf), 23 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1, in part: "For every measurable permutation rule `π` depending on `M`, the laws `(D_e)`, `S`, `V`, and `R`, the rule accepts an independent set `A`, irrevocably deciding at each arrival using only the available history, and `E[Σ_{e∈A} V_e] ≥ 2^{−310} E[OPT_M(V)]`." Here `R` is the random seed of the rule.

**Lean.** OpenAI's list of formal proofs names a Lean proof of the theorem ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/111.md), statement file `MatroidProphet.lean`). We did not run it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here. The statement of Corollary 7.1 was read too.

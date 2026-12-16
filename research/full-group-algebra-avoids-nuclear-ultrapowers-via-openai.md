---
rg: 2
id: full-group-algebra-avoids-nuclear-ultrapowers-via-openai
kind: route
title: "OpenAI: an ascending HNN extension with a finite-dimensional representation that never returns under its self-embedding"
target: full-group-algebra-avoids-nuclear-ultrapowers
requires: []
---

**By citation.** OpenAI, [*An explicit obstruction to nuclear norm-ultrapower embeddings*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/An-explicit-obstruction-to-nuclear-norm-ultrapower-embeddings-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1: "Let `G = Z[1/2]^3 ⋊ (SL_3(Z) × Z)`, `(M, k) · v = 2^k M v`, and let `A = C*(G)` be its full group C*-algebra. Then `A` is separable and unital. For every nonzero unital nuclear C*-algebra `B` and every free ultrafilter `ω` on `N`, there is no unital embedding `A → B^ω`. In particular, `A` does not embed unitally into `O_2^ω`."

**Lean.** OpenAI's list of formal proofs names a Lean proof of the existence of such a full group C*-algebra ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/292.md), statement file `NuclearUltrapower.lean`). We did not run it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The introduction, the outline of the proof and Section 6 were read. The proof in Sections 2 to 5 was not read here.

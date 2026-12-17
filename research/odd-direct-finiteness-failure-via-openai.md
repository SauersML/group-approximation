---
rg: 2
id: odd-direct-finiteness-failure-via-openai
kind: route
title: "OpenAI: Kaplansky's direct-finiteness conjecture fails in one odd characteristic"
target: direct-finiteness-fails-in-one-odd-characteristic
requires: []
---

**By citation.** OpenAI, [*A Counterexample to Kaplansky's Direct-Finiteness Conjecture in Odd Characteristic*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-Counterexample-to-Kaplanskys-Direct-Finiteness-Conjecture-in-Odd-Characteristic-September-26-2026/paper.pdf), 26 September 2026, Theorem 1.1.

**The theorem in the source.** "Put `m = binom(1200, 600)`, `p = min{h in Z : h > 1, h | (m!)^2 + 1}`. Then `p` is an odd prime. There are a specified field `K` of order `p^4`, a specified finitely generated group `G` containing torsion, and specified finite sums `a, b in K[G]` satisfying `ab = 1` and `ba != 1`." (Formulas written in plain signs.)

**Lean.** OpenAI's list of formal proofs names a Lean proof of this theorem ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/197.md), statement file [`OddKaplansky.lean`](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/OddKaplansky.lean), theorem `OAI.OddKaplansky.main_theorem`). The statement there has the same prime, a field with `p^4` elements, a finitely generated group with an element of finite order other than 1, and `a * b = 1`, `b * a != 1`. The linked file contains only the statement; the proof is elsewhere in their library. We did not run it.

**Who.** The paper names OpenAI as its only author. We know of no journal version.

**What we checked.** The statement, in the paper and in the Lean statement file, both at the commit in the links. The proof was not checked here.

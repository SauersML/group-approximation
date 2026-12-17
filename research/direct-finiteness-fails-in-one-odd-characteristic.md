---
rg: 2
id: direct-finiteness-fails-in-one-odd-characteristic
kind: claim
title: "For one odd prime p there are a field k of order p^4, a finitely generated group G and a, b in k[G] with ab = 1 and ba != 1 (OpenAI)"
distinct_from:
  direct-finiteness-fails-in-every-positive-char: "That is for every prime, over the field with p elements and with a finitely presented group without torsion, from a preprint of November 2026. This is for one odd prime, over a field of order p^4 and with a finitely generated group with torsion. It is earlier, and OpenAI lists a Lean proof of it."
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*A Counterexample to Kaplansky's Direct-Finiteness Conjecture in Odd Characteristic*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-Counterexample-to-Kaplanskys-Direct-Finiteness-Conjecture-in-Odd-Characteristic-September-26-2026/paper.pdf), 26 September 2026, Theorem 1.1.

**Statement.** Let `m = binom(1200, 600)`, and let `p` be the smallest divisor greater than 1 of `(m!)^2 + 1`. Then `p` is an odd prime. There are a field `k` of order `p^4`, a finitely generated group `G` that has elements of finite order other than 1, and `a, b` in `k[G]` with `ab = 1` and `ba != 1`.

**The question it answers.** Kaplansky asked whether `ab = 1` implies `ba = 1` in every group algebra over a field. In characteristic zero it does, by Kaplansky. The first failure, in characteristic two, is an earlier paper of OpenAI (23 September 2026). This one is in an odd characteristic.

**What it gives us.** One can pass to a finitely presented group and to coefficients in the field with `p` elements, for the same `p`. This is the lemma in `mutual-domination-without-homotopy-equivalence-dim-5`, where it leads to infinitely many finite polyhedra that dominate each other, no two of them homotopy equivalent. That page needs an odd prime.

**What it does not say.** It is about this one prime. For all primes see `direct-finiteness-fails-in-every-positive-char`.

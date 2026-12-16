---
rg: 2
id: one-matrix-point-tests-noncommutative-formulas-via-openai
kind: route
title: "OpenAI: a deterministic polynomial-time rational matrix hitting point for noncommutative formulas"
target: one-matrix-point-tests-noncommutative-formulas
requires: []
---

**By citation.** OpenAI, [*One Rational Matrix Hitting Point for Noncommutative Formulas*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/One-Rational-Matrix-Hitting-Point-for-Noncommutative-Formulas-September-24-2026/One-Rational-Matrix-Hitting-Point-for-Noncommutative-Formulas-September-24-2026.pdf), 24 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1: "There is a deterministic algorithm which, given integers `n, s ≥ 1`, constructs a tuple `T_{n,s} ∈ Mat_d(Q)^n`, `d ≤ 2ns^2`, in time polynomial in `n, s`, measured in bit operations. [...] For every field `F` of characteristic zero and every `0 ≠ f ∈ Form_{n,s}(F)`, `f(T_{n,s}) ≠ 0`".

**Why this is the target.** The second part is Theorem 1.1 of OpenAI, [*Polynomial Hitting Lists for Noncommutative Rational Formulas*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Polynomial-Hitting-Lists-for-Noncommutative-Rational-Formulas-September-24-2026/Polynomial-Hitting-Lists-for-Noncommutative-Rational-Formulas-September-24-2026.pdf), 24 September 2026: "For every nonzero admissible rational formula `Φ` in `n` variables of size at most `s`, some tuple in `H_{n,s}` is a defined evaluation of `Φ` with invertible value." The part on positive characteristic is the main theorem of OpenAI, [*Uniform Matrix Hitting Points in Every Positive Characteristic*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Uniform-Matrix-Hitting-Points-in-Every-Positive-Characteristic-October-4-2026/uniform-matrix-hitting-points-positive-characteristic.pdf), 4 October 2026.

**Lean.** OpenAI's list of formal proofs names a Lean proof of the detecting property of one tuple (first part, without the bounds on time and size) ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/116.md), statement file `FormulaHitting.lean`). We did not run it. The same page names one for the second part, with the polynomial bounds (`RationalHitting.lean`). Positive characteristic is not covered.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here. The same for the second and the third paper.

# The equation (1 − x₁)u = bv in the group ring of Thompson's group F

This package answers a question of V. Guba with a proof checked by Lean 4.

**The question.** *Amenability problem for Thompson's group F: state of the art*,
[arXiv:2305.07113v4](https://arxiv.org/abs/2305.07113v4) (journal of Groups, Complexity, Cryptology
15:1 (2023)), Question 3.20, p. 3:18:

> Let R = K[F] be a group ring of F over a field K. Is it true that for any element b ∈ R, the
> equation (1 − x₁)u = bv has a non-zero solution in R?

It is also Question 1 of [arXiv:2201.02308](https://arxiv.org/abs/2201.02308).

**The answer** is yes, for every field K. For b ≠ 0 the common multiple bv can be taken non-zero.

## The statements

[`GubaThompson/Challenge.lean`](GubaThompson/Challenge.lean) states two theorems over Mathlib alone:

- `GubaThompson.question_3_20`, the question as printed;
- `GubaThompson.question_3_20_common_multiple`, the form with bv ≠ 0 for b ≠ 0.

[`GubaThompson/ModelTests.lean`](GubaThompson/ModelTests.lean) checks that the statements are neither
vacuous nor trivially true.

## The idea of the proof

Guba proved the same statement with x₀ in place of x₁ (Theorem 3.18 of the survey). In the action of F
on a half line, let H be the subgroup of elements that fix (−∞, 1]. It contains x₁, and it is isomorphic
to F by a map that sends x₁ to x₀. So Theorem 3.18 holds for x₁ inside K[H].

For every c in F, one of cHc⁻¹ and c⁻¹Hc is contained in H. So any finitely many conjugates of H form a
chain, and going up the chain gives a non-zero common right multiple of any finitely many elements
1 − g with g conjugate to x₁. Finally t(1 − t⁻¹x₁t) = (1 − x₁)t for every t in F. If v is a common right
multiple of the elements 1 − t⁻¹x₁t with t in the support of b, then bv lies in (1 − x₁)K[F].

| Files | Content |
|---|---|
| `Generators`, `BrownPresentation`, `UniformWords` | Brown's presentation of F and its faithful action on ℚ |
| `GridAffine`, `GeometricF`, `PLMoves` | F as a group of piecewise linear maps |
| `ThompsonF`, `ThompsonShift`, `ThompsonOrder` | Guba's presentation, the subgroup H, and K[F] has no zero divisors |
| `PositiveFrame`, `ShiftCount`, `ShiftOre`, `ShiftOreBrown` | a proof of Guba's Theorem 3.18 |
| `NestedSupports`, `ConjugateAbsorption`, `X1Answer`, `X1AnswerThompson` | the passage from x₀ to x₁ |
| `Solution` | the two theorems |

## What is not claimed

- Nothing here bears on the amenability of F. F is not amenable (OpenAI, preprint of 23 September 2026;
  exposition by S. Kim and Y. Lodha, [arXiv:2610.18360](https://arxiv.org/abs/2610.18360)), so by
  D. Kielak's theorem ([arXiv:1605.09133](https://arxiv.org/abs/1605.09133), Theorem A.1) some two non-zero
  elements of K[F] have no non-zero common right multiple. The theorems say that 1 − x₁ is never one of
  the two.
- Theorem 3.18 is Guba's. It is reproved here so that nothing is assumed.
- For b = 0 the printed question is trivial.
- The distance from Guba's own results is short. The proof of his Corollary 3.21 already goes up a chain of
  the same kind, for x₀, …, x_m. New here are that all conjugates of x₁ can be treated in this way, because
  the conjugates of H are nested, and the identity that absorbs the support of b.
- The answer was first committed to this repository in September 2026, before the preprint on
  nonamenability. Searches of arXiv, Zenodo, papers citing the question, the web and the Palomar registry,
  repeated on 15 and 16 December 2026, found no earlier answer, and no known results that give one when
  they are put together. A search can miss things. One item could not be read: T. Nishinaka, *Properties of
  the elements of the group algebra of Thompson's group F*, conference paper, 24 January 2026,
  [doi:10.5281/zenodo.18362633](https://doi.org/10.5281/zenodo.18362633), whose files are restricted.

## Checking it

`comparator-guba-thompson.json` names the compared theorems. The workflow `Palomar package` builds the
package, prints the axioms of both theorems (only `propext`, `Classical.choice` and `Quot.sound` are
allowed) and, when the commit message asks for it, runs the complete Palomar preflight.

## How it was made

The mathematical argument was found by Astra, an AI system, using a custom proof tool. It builds on
Guba's Theorem 3.18. Claude (Anthropic) wrote the Lean development and all text. Another AI agent compared
the statements with the paper. No human expert has reviewed this work.

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).

---
rg: 2
id: semialgebraic-universal-covers-are-products-via-openai
kind: route
title: "OpenAI: the classification of semialgebraic universal covers, and bounded domains with compact quotient"
target: semialgebraic-universal-covers-are-products
requires: []
---
**By citation.** OpenAI, [*Semialgebraic universal covers of normal projective varieties*](https://github.com/openai/math/tree/main/preprints/Semialgebraic-universal-covers-of-normal-projective-varieties-September-24-2026), 24 September 2026, Theorem 1.1, for part 1, and
OpenAI, [*Symmetry of semialgebraic bounded domains with compact quotient*](https://github.com/openai/math/tree/main/preprints/Symmetry-of-semialgebraic-bounded-domains-with-compact-quotient-September-24-2026), 24 September 2026, Theorem 1.1, for part 2.

- Part 1: "The following conditions are equivalent: (i) X~ is biholomorphic to a semialgebraic open subset of a projective variety.
  (ii) There are an integer m >= 0, a bounded symmetric domain D, and a simply connected normal projective variety F such that
  X~ ~= D x C^m x F." (Here `~=` means biholomorphic.)
- Part 2: "Let U be a nonempty connected semialgebraic bounded open subset of a complex affine variety. Suppose that a group Gamma
  of biholomorphisms acts properly discontinuously on U and that U/Gamma is compact. Then U is smooth and is biholomorphic to a
  bounded symmetric domain."

The remark on groups on the target page is ours. The full automorphism group of a bounded symmetric domain acts faithfully on the Lie
algebra of its identity component: an element that commutes with the identity component fixes every point, since each point is the
only fixed point of its stabilizer there.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/058.md)): part 2. Part 1 is not in it. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.

---
rg: 2
id: abelian-fourier-transform-cost-via-openai
kind: route
title: "OpenAI: the logarithmic exponent of finite Fourier transforms is one half"
target: abelian-fourier-transform-costs-n-times-root-log-n
requires: []
---
**By citation.** OpenAI, [*The logarithmic exponent of finite Fourier transforms*](https://github.com/openai/math/tree/main/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026), 24 November 2026, Theorem 1.1, for parts 1 and 2, and Corollary 8.2 (with one product) for part 4,
and OpenAI, [*An explicit power saving for the exact discrete Fourier transform*](https://github.com/openai/math/tree/main/preprints/An-explicit-power-saving-for-the-exact-discrete-Fourier-transform-September-25-2026), 25 September 2026, Corollary 1.2, for part 3.

- For parts 1 and 2 let `T` be the direct sum of the Fourier transforms of `J` groups of order `N`, each forward or inverse. The theorem bounds the smallest number of gates from below by `c J N (log N)^(1/2)` and from
  above by `C_e J N (1 + log N)^(1/2 + e)`. Logarithms are to base two.
- The other September paper, OpenAI, [*Finite tensor savings and exact Fourier circuits*](https://github.com/openai/math/tree/main/preprints/Finite-tensor-savings-and-exact-Fourier-circuits-September-25-2026), Theorem 1.1, has circuits with `o(n log n)` gates along an unbounded sequence of lengths.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/130.md)): parts 1 and 2 for forward and inverse transforms, the circuits of the other September paper, and a uniform algorithm with a power saving. For part 4
it has the upper bound only ([second scope page](https://github.com/openai/math/blob/main/lean/docs/379.md)). We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.

---
rg: 2
id: cubic-gauss-sums-over-primes-are-biased-via-openai
kind: route
title: "OpenAI: an unconditional first moment for cubic Gauss sums"
target: cubic-gauss-sums-over-primes-are-biased
requires: []
---
**By citation.** OpenAI, [*An unconditional first moment for cubic Gauss sums*](https://github.com/openai/math/tree/main/preprints/An-unconditional-first-moment-for-cubic-Gauss-sums-September-25-2026), 25 September 2026, Theorem 1.1 (First moment over primary primes); the form with Kummer's sums is formula (1.5), the powers are in Theorem A.1 and (A.14).

Remark 1.2 of the paper says that the paper of Dunn and Radziwill, in version 3 on the arXiv (14 May 2024), prints the same constant for two sums that differ by a factor of two, and that the theorem proves the version over all primary primes. We state both forms with their own constants.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/023.md)): the theorem with sharp cutoff, and that the same sum with a fixed angular factor that is not constant is of smaller order. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.

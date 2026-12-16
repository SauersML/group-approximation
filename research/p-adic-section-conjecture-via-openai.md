---
rg: 2
id: p-adic-section-conjecture-via-openai
kind: route
title: "OpenAI: every section of the fundamental group of a p-adic curve comes from a point"
target: p-adic-section-conjecture
requires: []
---
**By citation.** OpenAI, [*The p-adic section conjecture*](https://github.com/openai/math/tree/main/preprints/The-p-adic-section-conjecture-October-6-2026), 6 October 2026. (This is the date on the title page of the edition we read.)

- Theorem 1.1: "For every prime p, every finite extension k/Q_p, and every smooth proper geometrically connected curve X/k of genus
  at least two, the map" from `X(k)` to the continuous sections of `pi_1(X) -> G_k`, up to conjugation by the geometric fundamental
  group, "is bijective."
- The global consequence is Theorem 8.2 with the criteria of Section 8.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI's list names no Lean proof for it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.

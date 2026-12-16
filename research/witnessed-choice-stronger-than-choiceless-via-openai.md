---
rg: 2
id: witnessed-choice-stronger-than-choiceless-via-openai
kind: route
title: "OpenAI: a sentence with one witnessed choice operator that has no equivalent without choice"
target: witnessed-choice-is-stronger-than-choiceless-ptime
requires: []
---
**By citation.** OpenAI, [*Witnessed symmetric choice is strictly stronger than choiceless polynomial time with counting*](https://github.com/openai/math/tree/main/preprints/Witnessed-symmetric-choice-is-strictly-stronger-than-choiceless-polynomial-time-with-counting-September-24-2026), 24 September 2026, Theorem 1.1.

- "There exist a vocabulary of eight binary relations, a fixed polynomial p, and a CPT + WSC sentence (Phi, p) with one occurrence of a WSC operator such that: (i)
  (Phi, p) has a Boolean value on every finite structure; (ii) no CPT sentence over [the vocabulary] has the same true-model class." (Letters for the
  vocabulary are left out here.)

This is the target.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/243.md)): the theorem. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.

---
rg: 2
id: partition-principle-does-not-imply-choice-via-openai
kind: route
title: "OpenAI: a symmetric extension in which surjections can be turned around but Choice fails"
target: partition-principle-does-not-imply-choice
requires: []
---
**By citation.** OpenAI, [*The Partition Principle does not imply Choice*](https://github.com/openai/math/tree/main/preprints/The-Partition-Principle-does-not-imply-Choice-September-24-2026), 24 September 2026.

- Theorem 1.1: "If ZF is consistent, then so is ZF + PP + AC_WO + not AC."
- Theorem 1.2 is part 2. It adds that every countable sequence of elements of `V` that belongs to the submodel already belongs
  to `V`.
- Remark 7.3 has the consequence for the dual Cantor--Schroeder--Bernstein principle and for the Weak Partition Principle.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/244.md)): part 1; and a transitive model over a countable transitive ground that contains a strongly inaccessible cardinal, which is a weaker form of part 2. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.

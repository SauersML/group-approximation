---
rg: 2
id: partition-principle-does-not-imply-choice
kind: claim
title: "If ZF is consistent, so is ZF with the Partition Principle and without the Axiom of Choice (OpenAI)"
---
**ESTABLISHED (literature import)** by `partition-principle-does-not-imply-choice-via-openai`. The theorem is due to
OpenAI, [*The Partition Principle does not imply Choice*](https://github.com/openai/math/tree/main/preprints/The-Partition-Principle-does-not-imply-Choice-September-24-2026), 24 September 2026.

**In plain words.** The Partition Principle says: if a set can be cut into parts, then there are not more parts than elements.
This sounds obvious, but the usual reason picks one element from every part, and that is the Axiom of Choice. It was open whether
the principle is just as strong as Choice. It is weaker.

**Statement.** The Partition Principle `PP`: whenever there is a surjection from `X` onto `Y`, there is an injection from `Y` into
`X`. Let `AC_WO` be Choice for families indexed by an ordinal.
1. If `ZF` is consistent, then so is `ZF + PP + AC_WO + not AC`.
2. Every countable transitive model `V` of `ZFC` has a set forcing extension `V[G]` with a transitive symmetric submodel between
   `V` and `V[G]`, with the same ordinals, in which `ZF + PP + AC_WO + not AC` holds.

`PP` implies `AC_WO` in `ZF`; that is classical, as the paper says, so `AC_WO` is not an additional strength.

**What it gives us.** The same models satisfy the dual Cantor--Schroeder--Bernstein principle (surjections both ways give a
bijection), since `PP` implies it. So this principle does not imply Choice either. The proofs in this graph are written in `ZFC`;
nothing in them changes.

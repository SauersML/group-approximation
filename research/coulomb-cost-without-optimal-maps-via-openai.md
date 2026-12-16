---
rg: 2
id: coulomb-cost-without-optimal-maps-via-openai
kind: route
title: "OpenAI: a counterexample to the Monge ansatz for three marginals and the Coulomb cost"
target: three-marginal-coulomb-cost-without-optimal-maps
requires: []
---
**By citation.** OpenAI, [*A counterexample to the Monge ansatz for the three-marginal Coulomb cost*](https://github.com/openai/math/tree/main/preprints/A-counterexample-to-the-Monge-ansatz-for-the-three-marginal-Coulomb-cost-September-25-2026), 25 September 2026, Theorem 1.1 (parts 1 and 2), Proposition 6.1 (part 3) and Theorem 7.1 (other dimensions and powers).

- "The maps in the theorem are arbitrary Borel maps. In particular, the conclusion concerns existence of any Monge optimizer and includes maps with no cyclic relation or regularity."
- "This is a density-regularity statement; no external potential or ground-state realization is asserted."

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/373.md)): parts 1 to 3 on `R^3`, not the other dimensions and powers. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.

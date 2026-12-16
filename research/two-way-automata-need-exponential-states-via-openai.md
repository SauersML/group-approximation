---
rg: 2
id: two-way-automata-need-exponential-states-via-openai
kind: route
title: "OpenAI: exponential lower bounds for determinization and complement of two-way automata"
target: two-way-automata-need-exponentially-many-states
requires: []
---
**By citation.** OpenAI, [*An exponential two-way deterministic state lower bound for one-way liveness*](https://github.com/openai/math/tree/main/preprints/An-exponential-two-way-deterministic-state-lower-bound-for-one-way-liveness-September-25-2026), 25 September 2026, Theorem 1.1 and
Corollary 1.2, for part 1, and OpenAI, [*An exponential state lower bound for two-way nondeterministic complementation*](https://github.com/openai/math/tree/main/preprints/An-exponential-state-lower-bound-for-two-way-nondeterministic-complementation-September-25-2026), 25 September 2026, Theorem 1.1, for part 2.

- Part 1: "For every integer h >= 2, the language OWL_h is recognized by a nondeterministic automaton with h + 3 states using no left moves. Every equivalent deterministic two-way automaton with s states satisfies" the bound.
- Part 2 is the statement of the second theorem. "In particular, there is no polynomial state bound for complementation that is independent of the finite alphabet."

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/129.md)): both parts. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.

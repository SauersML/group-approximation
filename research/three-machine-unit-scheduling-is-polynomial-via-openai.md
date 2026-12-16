---
rg: 2
id: three-machine-unit-scheduling-is-polynomial-via-openai
kind: route
title: "OpenAI: a polynomial-time algorithm for three-machine unit-job scheduling"
target: three-machine-unit-scheduling-is-polynomial
requires: []
---

**By citation.** OpenAI, [*A Polynomial-Time Algorithm for Three-Machine Unit-Job Scheduling*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-polynomial-time-algorithm-for-three-machine-unit-job-scheduling-September-24-2026/paper.pdf), 24 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1, in part: "There is a uniform deterministic algorithm that constructs a feasible schedule of minimum makespan. Given also an integer deadline `1 ≤ T ≤ n`, it decides feasibility exactly and returns a schedule whenever the answer is affirmative. Both tasks can be performed in `O((L + 2)^{150020})` steps on a deterministic multitape Turing machine, where `L` is the total binary input length."

**Lean.** OpenAI's list of formal proofs names a Lean proof of the theorem ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/124.md), statement file `ThreeMachine.lean`). We did not run it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.

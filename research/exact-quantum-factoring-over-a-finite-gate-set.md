---
rg: 2
id: exact-quantum-factoring-over-a-finite-gate-set
kind: claim
title: "Reported: A polynomial-time uniform family of quantum circuits over one fixed finite gate set outputs the complete prime factorization of every integer N >= 2 with probability one (OpenAI)"
---

**REPORTED (2026-12-16), not compared with the paper by a second reader.** So this page has no route. The theorem is reported from a paper of OpenAI and is not a result of this repository:
OpenAI, [*Exact quantum factoring over a fixed finite gate set*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Exact-quantum-factoring-over-a-fixed-finite-gate-set-September-25-2026/main.pdf), 25 September 2026, Theorem 1.1.

**Statement.** There is a family of quantum circuits, one for each bit length, with the following properties.

- For every integer `N ≥ 2` the circuit for its bit length outputs the list of all primes whose product is `N`, with multiplicities, with probability exactly one.
- The numbers of gates and of qubits are at most a fixed polynomial in the bit length, and a deterministic classical algorithm writes down the circuit in polynomial time.
- One finite set of gates is enough for all lengths: NOT, CNOT, Toffoli, Hadamard, `diag(1, i)`, their inverses, and the versions of all these with one control.

**What was known before, as told in the paper.** Shor's algorithm factors in polynomial time with bounded error. A proposed factorization can be checked, but a procedure that repeats until it succeeds need not have a polynomial bound for its worst case. Mosca has an exact factoring algorithm in a model where gates may have parameters that are found during the computation. Imran finds orders exactly if a multiple of the unknown order is given.

**What it gives us.** No page of ours uses it yet.

**What it leaves open.** The paper does not present its circuits as a practical improvement, since the polynomials are large. It claims no classical algorithm that factors in polynomial time.

**What we checked.** The author of this page read the statement of the theorem and the introduction in the paper, not the proof. OpenAI's list names a Lean proof of the theorem ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/279.md)); we did not run it.

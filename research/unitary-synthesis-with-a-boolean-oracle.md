---
rg: 2
id: unitary-synthesis-with-a-boolean-oracle
kind: claim
title: "One uniform polynomial-size quantum circuit approximates every n-qubit unitary within a constant error, once a suitable Boolean oracle is given (OpenAI)"
---

**ESTABLISHED (literature import)** by `unitary-synthesis-with-a-boolean-oracle-citation`. The result is OpenAI's, not ours.

**Theorem.** There are a polynomial `p` and a deterministic algorithm that on input `n >= 1` writes down in time `p(n)` a quantum circuit `A_n` with the gates `H, T, T^*, CNOT` and queries to one Boolean function `f` on at most `p(n)` bits. The numbers of qubits, gates and queries are at most `p(n)`. For every unitary
`U` in `U(2^n)` there is such a function `f` for which the channel computed by `A_n` with `f` differs from `X -> U X U^*` by at most `1/2` in the diamond norm (without a factor `1/2` in the definition of the norm).

This answers the question of S. Aaronson and G. Kuperberg on unitary synthesis, in the form with constant error, with yes.

**What it does not say.** The function `f` depends on `U`. How hard it is to compute `f` is not bounded, and no efficient way to find it is given. The error is a constant; smaller errors are not claimed on this page.

Source: OpenAI, *Polynomial-Time Unitary Synthesis from a Boolean Oracle*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Polynomial-Time-Unitary-Synthesis-from-a-Boolean-Oracle-October-5-2026

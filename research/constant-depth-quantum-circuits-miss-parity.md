---
rg: 2
id: constant-depth-quantum-circuits-miss-parity
kind: claim
title: "Quantum circuits of constant depth from one-qubit gates and Toffoli gates of any size, with polynomially many qubits, cannot compute parity (OpenAI)"
---
**ESTABLISHED (literature import)** by `constant-depth-quantum-circuits-miss-parity-via-openai`. The theorem is due to
OpenAI, [*Product-projection localization and the QAC0 parity lower bound*](https://github.com/openai/math/tree/main/preprints/Product-projection-localization-and-the-QAC0-parity-lower-bound-September-24-2026), 24 September 2026.

A second proof is in OpenAI, [*Regular trajectories, pruning and quantum parity*](https://github.com/openai/math/tree/main/preprints/Regular-trajectories-pruning-and-quantum-parity-September-24-2026), 24 September 2026.

**In plain words.** Is the number of ones in a long string even or odd? Take a quantum computer that may do only a fixed number of rounds, where each qubit takes part in at most one operation per round, and whose number of qubits is at most a fixed power of the length of the string. It may do anything to a single qubit, and it has one kind of operation that may act on very many qubits: turn one qubit over if all the others are 1. For long strings it cannot answer the question reliably. It cannot even be better than guessing by a fixed amount on every string.

**Statement.** A circuit starts with `n` input qubits and further qubits in state `0`. Each layer consists of arbitrary one-qubit unitaries and Toffoli gates with any number of controls, on disjoint sets of qubits. At the end one fixed qubit is measured; the others are ignored. Fix `d`, `c` and `0 < e <= 1/2`. For all large `n`, no circuit with at most `d` layers and at most `n^c` qubits gives
the parity of `x` with probability at least `1/2 + e` for every `x` in `{0, 1}^n`.

It follows that such circuits cannot carry out the fan-out operation, which copies one bit into many.

**History, as told in the papers.** The question and the conjecture are Moore's. For circuits without quantum effects the corresponding theorem is by Furst, Saxe and Sipser and by Ajtai. The earlier results restrict the number of extra qubits or the depth. With a bound on the extra qubits: Fang, Fenner, Green, Homer and Zhang; Bera (no extra qubits); Nadimpalli, Parham, Vasconcelos and Yuen; Anshu, Dong, Ou and Yao, and then Dong, Ou and Yao, both with slightly more than linearly many.
For small depth, where only layers with gates on several qubits are counted: Pade, Fenner, Grier and Thierauf excluded exact computation in depth two if the other qubits must end in a clean state, and the same four authors later without this condition. Joshi, Tal, Vasconcelos and Wright excluded exact computation in depth three, with any number of qubits. A preprint of Kintali of September 2026 reports that in depth three even the average success is exponentially close to guessing, and that exact computation in depth four needs exponentially many gates. Rosenthal had bounds for the harder task of approximating the whole unitary operation.

**What it gives us.** No page here depends on it yet.

**Not said.** The circuits have no measurements in between and no fan-out gate. How large `n` must be is not given.

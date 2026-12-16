---
rg: 2
id: hamiltonian-fixed-points-below-stable-morse
kind: claim
title: "A nondegenerate Hamiltonian diffeomorphism of a closed Kaehler manifold can have fewer fixed points than the stable Morse number (OpenAI)"
---

**ESTABLISHED (literature import)** by `hamiltonian-fixed-points-below-stable-morse-citation`. The result is OpenAI's, not ours.

The stable Morse number `SM(M)` of a closed manifold `M` is the least number of critical points of a Morse function on `M x R^k`, over all `k >= 0`, that for `k > 0` is equal to a nondegenerate quadratic form in the `R^k`-variable `z` for all large `|z|`.

**Theorem.** For every `m >= 1` there are a simply connected closed Kaehler manifold `M_m` of real dimension 22 and a smooth one-periodic Hamiltonian on it such that all fixed points of the time-one map are nondegenerate, all their orbits are contractible loops, and

    SM(M_m) = 80 + 1968 m,      number of fixed points = 80 + 1952 m.

So the lower bound by the stable Morse number, proposed for nondegenerate Hamiltonian fixed points, is false, and the difference `16 m` is not bounded.

**The ordinary Morse number,** an earlier paper: [*A nondegenerate counterexample to the Morse-number Arnold bound*](https://github.com/openai/math/tree/main/preprints/A-nondegenerate-counterexample-to-the-Morse-number-Arnold-bound-September-23-2026), 23 September 2026. There are a closed connected symplectic manifold `M` of real dimension 12 and a smooth one-periodic Hamiltonian on it
such that all fixed points of the time-one map are nondegenerate, all their orbits are contractible, and their number is `chi(M) + 128`, which is smaller than the number of critical points of every Morse function on `M`. The difference can be made larger than any given number, with `M` depending on it.

**The bound by integral Floer homology can be attained:** [*Sharpness of the Cyclic Integral Floer Bound Below the Stable Morse Number*](https://github.com/openai/math/tree/main/preprints/Sharpness-of-the-Cyclic-Integral-Floer-Bound-Below-the-Stable-Morse-Number-October-5-2026), 5 October 2026. Let `b` be the sum of the ranks of the groups `H_i(M;Z)`, and for `j = 0, 1` let `d_j` be the least number of
generators of the torsion of the sum of all `H_i(M;Z)` with `i = j` modulo 2. There are a simply connected closed Kaehler manifold `M` of complex dimension 1666 with minimal Chern number one and a smooth one-periodic Hamiltonian with nondegenerate fixed points, all with contractible orbits, whose number is
`b + 2 d_0 + 2 d_1 = 1872232`, while `SM(M) = 1872264`.

**What it does not say.** It does not touch the lower bounds by homology that are known (the one with `b + 2 d_0 + 2 d_1`, for minimal Chern number one, is due to Bai and Xu). The bound by the stable Morse number is true for generic Hamiltonians if the symplectic class and the first Chern class vanish on `pi_2(M)` (Dimitroglou Rizell and Golovko); these examples do not satisfy that.

Source: OpenAI, *Hamiltonian Fixed Points Below the Stable Morse Number in Dimension Twenty-Two*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Hamiltonian-Fixed-Points-Below-the-Stable-Morse-Number-in-Dimension-Twenty-Two-October-5-2026

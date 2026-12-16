---
rg: 2
id: hamiltonian-cycle-needs-superpoly-circuits
kind: claim
title: "Arithmetic circuits for the Hamiltonian cycle polynomial of order N over every field, and for the permanent outside characteristic 2, need at least exp(c (log N)^2/(log log N)^2) gates for all large N, with an absolute constant c > 0 (OpenAI)"
---

**ESTABLISHED (literature import)** by `hamiltonian-cycle-needs-superpoly-circuits-citation`. The result is OpenAI's, not ours.

**Terms.** For an `N x N` matrix `X` of variables let `Per_N` be the sum over all permutations `p` of the products of `X_(i,p(i))` over `i = 1, ..., N`, and let `HC_N` be the same sum over the permutations with a single cycle. For a form `f` of degree `D` over a field `F` let `b_F(f)` be the least `s` such that `f` lies in the Zariski closure, over the algebraic closure of `F`, of the set of components of degree `D` of outputs of circuits with at most `s` gates. A gate is one binary addition, subtraction or multiplication; variables and scalars are free, and polynomials inside the circuit may have any degree. The number of gates of an exact circuit for `f` is at least `b_F(f)`.

**Theorem.** There is an absolute constant `c > 0` such that for each characteristic `q`, zero included, there is `N_0(q)` with the following property. For every field `F` of characteristic `q` and every `N >= N_0(q)`

    b_F(HC_N)  >=  exp( c (log N)^2 / (log log N)^2 ).

The same bound holds for `Per_N` if `q` is not 2.

Source: OpenAI, *Circuit lower bounds for Hamiltonian cycle and the permanent*, 24 November 2026, https://github.com/openai/math/tree/main/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026

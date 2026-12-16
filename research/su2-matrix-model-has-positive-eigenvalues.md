---
rg: 2
id: su2-matrix-model-has-positive-eigenvalues
kind: claim
title: "The relative SU(2) Hamiltonian of the BFSS matrix model has infinitely many positive eigenvalues, tending to infinity, with square-integrable eigenvectors (OpenAI)"
---

**ESTABLISHED (literature import)** by `su2-matrix-model-has-positive-eigenvalues-citation`. The result is OpenAI's, not ours.

**The operator.** Write `x` in `R^27` as `x_i^a` with `i = 1, ..., 9` and `a = 1, 2, 3`. Let `F` be an irreducible complex Clifford module with self-adjoint generators `th_s^a`, `s = 1, ..., 16`, and `{th_s^a, th_t^b} = 1` if `(s, a) = (t, b)` and 0 otherwise. Fix real symmetric `16 x 16` matrices `g^1, ..., g^9` with `{g^i, g^j} = 2` if `i = j` and 0 otherwise, put `g^ij = (1/2)[g^i, g^j]`, and let `f_abc` be `sqrt(2)` times the sign of the permutation `abc`. The group `SU(2)` acts on functions from `R^27` to `F` by its adjoint action on the index `a`, lifted to `F`. On the smooth invariant functions with compact support put, summing over repeated indices,

    Q_s  =  -i g^i_(st) th_t^a d/dx_i^a  +  (1/2) f_abc x_i^b x_j^c g^ij_(st) th_t^a,        q(u) = (1/16) sum over s of ||Q_s u||^2.

The form `q` is closable. Let `H` be the self-adjoint operator of its closure, on the Hilbert space of all invariant square-integrable functions from `R^27` to `F`.

**Theorem.** There are an orthonormal sequence `u_1, u_2, ...` in the domain of `H` and real numbers `E_j > 0` tending to infinity with `H u_j = E_j u_j`.

**What it does not say.** The theorem is for `SU(2)` after the centre of mass is removed. Nothing is claimed for `SU(N)` with `N > 2`, and the eigenvalues are not computed.

Source: OpenAI, *Positive eigenvalues of the relative SU(2) BFSS Hamiltonian*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Positive-eigenvalues-of-the-relative-SU-2-BFSS-Hamiltonian-October-5-2026

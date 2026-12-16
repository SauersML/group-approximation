---
rg: 2
id: kernel-dimensions-pass-to-limits-of-groups
kind: claim
root: true
title: Whenever marked groups G_k converge to G, the von Neumann dimension of the kernel of every integral group-ring matrix over G_k converges to the one over G
distinct_from:
  kernel-dims-converge-at-free-and-typical-groups: that proves this for some limits; this is the statement for all limits of groups.
  determinant-approximation-fails-for-heisenberg: that is about determinants, which do not converge; this is about dimensions of kernels.
artifacts:
  - notes/new-branches/life-after-sofic.md
---

**In plain words.** Take a sequence of groups that agree with one fixed group on larger and larger finite pieces. In the limit, do they also agree with it on how much a given matrix sends to zero, even if none of them has finite models?

**What an answer makes possible.** One could still study every group through its neighbours, without any finite model.

**OPEN.** Let `F` be a free group of finite rank, let `N_k` and `N` be normal subgroups such that every finite subset of `F` meets `N_k` and `N` in the same set for all large `k`, and let `A` be a matrix over `Z[F]`. Is it true that

    dim ker(A on l^2(F/N_k)^n)  ->  dim ker(A on l^2(F/N)^n) ?

Here `dim` is von Neumann dimension, which exists for every group.

**Why this is the main question of the programme "life after sofic".** The statement speaks only about a quantity that every group has. But all proofs for general limits `F/N` that we know use that the groups `F/N_k` are sofic: an integer matrix of finite size has an integer determinant, and this keeps small eigenvalues away from `0`. For general groups that reason is gone: the lower bound for determinants fails (`determinant-conjecture-counterexample-exists`), and eigenvalues need not be algebraic integers (`integral-matrices-can-have-eigenvalue-one-over-p`). If the statement is still true, then dimension theory has a reason of its own to be continuous. If it is false, then groups that agree with `F/N` on larger and larger finite pieces can keep a kernel dimension different from that of `F/N`, and no finite piece shows why.

**Source.** It is known as the Lück approximation conjecture in the space of marked groups; see A. Jaikin-Zapirain, *L^2-Betti numbers and their analogues in positive characteristic*, Conjecture 2.5, and Jaikin-Zapirain and López-Álvarez, https://arxiv.org/abs/1810.12135.

**Known.**
- True if all `F/N_k` are sofic (Lück, Schick, Elek–Szabó; Jaikin-Zapirain for complex coefficients).
- True if `F/N` is virtually locally indicable, for example a free group or a one-relator group, with no condition on `F/N_k` (Jaikin-Zapirain and López-Álvarez, Theorem 1.5).
- True if `F/N` is a typical member of any closed family of groups, and always true in one direction: `limsup dim ker` over `F/N_k` is at most `dim ker` over `F/N` (`kernel-dims-converge-at-free-and-typical-groups`).
- It is equivalent to a uniform statement: for every `A`, the spectral mass of `A^*A` in `(0, delta)` tends to `0` with `delta`, uniformly over all quotients of `F` (item 4 there).

Checked on 2026-12-16: no proof and no counterexample found in this graph or on the web.

**Sub-questions.** `every-group-ring-eigenvalue-is-algebraic`, `torsion-free-integral-matrix-eigenvalue-1-over-p`. A separate main question about groups without finite models is `bernoulli-shift-entropy-classifies-for-every-group`.

## Attempts

**A counterexample from the eigenvalue `1/p^k`.** Over one group there are self-adjoint integral matrices `N_k` with the eigenvalue `p^(-k)` of multiplicity at least `theta > 0`, for all `k` (`integral-matrices-can-have-eigenvalue-one-over-p`). This is small spectrum of fixed mass, but for changing matrices. The step that breaks: to get one matrix over changing groups, `N_k` has to be written with bounded coefficients, and the obvious ways to do this cost about `k` extra dimensions and lower the mass to about `1/k`.

**A proof from a uniform bound.** It is enough to bound the determinant of each fixed `A` from below by a positive number that does not depend on the group. The known violations do not contradict this: there the logarithm of the determinant is at least minus a constant times the size of the matrix times the logarithm of its norm. No argument for such a bound over all groups is known to us. What would help: a substitute for "a nonzero integer has absolute value at least 1" that uses only the trace.

---
rg: 2
id: relator-map-is-never-open-at-models-of-perfect-groups
kind: claim
title: "Near a nontrivial matrix model of a perfect group, small changes of the generators can't produce all small changes of the relators"
---

**ESTABLISHED.** Proof: `relator-map-is-never-open-at-models-of-perfect-groups-pf`.

**Setting.** `G = <S | R>` is a finite presentation of a perfect group. For a tuple `U` of unitary `n × n` matrices, one for each generator, let `e(U)` be the largest `||r(U) - 1||` over the relators and `d(U)` the largest `||U_s - 1||` over the generators, in the operator norm. Let `u(n)` be the space of skew-hermitian matrices. The derivative of the relators at `U` is the linear map `L_U : u(n)^S → u(n)^R` with

    r(exp(tA) U) = exp( t L_U(A)_r + O(t^2) ) r(U).

Tuples get the maximum of the operator norms. Let `c(U)` be the largest `c ≥ 0` such that every `B` with `||B|| ≤ c` is `L_U(A)` for some `A` with `||A|| ≤ 1`. So `c(U) > 0` means that `L_U` is onto, and `1/c(U)` is the price.

**Theorem.** There is a constant `C`, depending only on the presentation, such that for all `n` and all `U`

    c(U) · d(U) ≤ C · e(U).

If there are more relators than generators, then `c(U) = 0`.

**What it is for.** Suppose that `c(U)` were bounded below for all `U` with small `e(U)`. Then Newton's method would turn every near-representation into a true representation nearby. A perfect group without finite-dimensional representations would not be MF. The theorem says that this hypothesis is never satisfied at a near-representation that is far from the trivial one. So one can use it only where there is nothing to prove.

**Where finite size is used.** For matrices a linear map between spaces of equal dimension is onto exactly if it is injective. Conjugating all generators by one matrix hardly changes the relators, so `L_U` is nearly 0 in these directions.

**What it does not cover.**
- The changes of the relators that satisfy the identities among the relators. If all of these can be reached, one is in the usual argument for stability by second cohomology.
- One special change, namely the one that makes the relators exact.
- Groups that are not perfect.

**Status.** The proof is by an AI agent. Two other AI agents have read the proof and found no error. No human expert has read it. One web search did not show it; we have not searched the literature thoroughly and do not claim that it is new. The argument for stability by second cohomology is due to De Chiffre, Glebsky, Lubotzky and Thom (arXiv:1711.10238), for the Frobenius norm.

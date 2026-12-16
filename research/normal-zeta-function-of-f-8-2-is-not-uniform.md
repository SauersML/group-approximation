---
rg: 2
id: normal-zeta-function-of-f-8-2-is-not-uniform
kind: claim
title: "The number of normal subgroups of index p^13 in the free nilpotent group of class 8 on two generators is not polynomial in p on residue classes (du Sautoy and Lee)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Marcus du Sautoy and Seungjai Lee, [*Non-PORC ideal counting in two-generator free nilpotent Lie rings*](https://arxiv.org/abs/2611.37339), arXiv 2611.37339v1, 27 November 2026, Theorems A and B.

**Statement.** Let `F` be the free nilpotent group of class 8 on two generators. For all large primes `p` the number of normal subgroups of index `p^13` in `F` is `P(p) + p^17 (p^2 - 1)(2p - 1) N_p`, where `P` is a polynomial with integer coefficients and `N_p` is the number of roots of `4z^3 - 10z^2 - 6z + 9` in the field with `p` elements. This number is not given by polynomials in `p` on the residue classes of any modulus, and there are no modulus `M` and rational functions `W_1, ..., W_M` in two variables such that for all large primes `p` the local normal subgroup zeta function of `F` at `p` is `W_i(p, p^(-s))` with `i` the residue class of `p` modulo `M`.

**The question it answers.** Grunewald, Segal and Smith had conjectured that for free nilpotent groups one rational function in `p` and `p^(-s)` gives the local normal subgroup zeta functions for all primes above the class; du Sautoy had twice asserted this for two generators in every class. The paper is an announcement, and a full account of the proofs and computations is in preparation.

**What it gives us.** A related failure of polynomial counting, for the number of groups of order `p^n`, is in `nilradical-higman-porc`.

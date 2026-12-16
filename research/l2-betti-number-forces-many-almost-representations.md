---
rg: 2
id: l2-betti-number-forces-many-almost-representations
kind: claim
title: A positive first L2-Betti number forces many almost representations, measured by rank, so no infinite finitely generated sofic torsion group with positive first L2-Betti number is flexibly stable in rank
root: true
distinct_from:
  parameter-density-of-almost-representations: that defines the density and bounds it below for groups given by power relations; here the bound uses only the first L2-Betti number and holds for every infinite finitely generated sofic group.
  torsion-groups-with-many-almost-representations: that constructs p-groups by hand; here the conclusion holds for all infinite finitely generated sofic torsion groups with positive first L2-Betti number, with a weaker constant.
---
Notation (the densities b(G) of almost representations and t(G) of true representations in GL_d(C), errors measured by rank, and k-flexible stability in rank over C) as in `parameter-density-of-almost-representations`. beta(G) is the first L2-Betti number.

**Theorem.** Let G be an infinite finitely generated sofic group. Then

b(G) >= beta(G)/4.

**Corollary.**

1. If G is as in the theorem and k-flexibly stable in rank over C, then 1 + beta(G)/4 <= k^2 (1 + t(G)).
2. An infinite finitely generated sofic torsion group with beta(G) > 0 is not k-flexibly stable in rank over C for any k >= 1 with k^2 < 1 + beta(G)/4. In particular it is not flexibly stable.
3. For every n >= 2 and every real x with 0 < x < n - 1 there is an infinite residually finite torsion group with n generators and beta(G) = x (`residually-finite-torsion-groups-take-every-value`). None of these groups is flexibly stable in rank.
4. For every prime p the groups in 3 can be chosen as p-groups (`residually-finite-p-groups-take-every-value`).

**In plain words.** The first L2-Betti number counts the infinitesimal ways to move the regular representation. Usually an infinitesimal move need not come from an actual one. But if one doubles the dimension, each infinitesimal move of an almost representation A is an actual almost representation: write A twice on the diagonal and the move in the upper right corner. This costs the factor 4 = 2^2, and nothing else.

**The test case.** In a finitely generated torsion group the subgroups of finite index see nothing of beta(G): each of them has finite abelianization. Accordingly the true representations do not see it either, t(G) <= 0. The almost representations do.

**What it does not say.** The matrices in the proof are not unitary, and they cannot be made unitary: a unitary matrix with the block form used here is block diagonal. So nothing follows for the Hilbert-Schmidt norm. For permutations see `free-by-cyclic-groups-have-many-almost-actions`.

**Trust.** Read by independent AI agents only. The analytic input is Lück's approximation theorem for sofic groups (Elek and Szabó), whose short proof is included.

**Literature (searched 2026-12-16, WebSearch).** For unitary matrices Shlyakhtenko, https://arxiv.org/abs/0710.4111, bounds the free entropy dimension below by cocycles with values in CG; for torsion groups this gives nothing, and the analogous bound by the L2-Betti number is open. Rank stability: Elek and Grabowski; Bachner, https://arxiv.org/abs/2602.05039. We found no earlier version of the theorem. The search was short.

**What it says about soficity.** Nothing new.

## Attempts

**A better constant (2026-12-16).** For free groups b = beta, and for the groups with power relations in `parameter-density-of-almost-representations` the bound has no factor 1/4. Block triangular matrices with m equal blocks would give beta(m-1)/(2m), so up to beta/2, if the entries above the diagonal could be chosen freely among the approximate cocycles, as for free groups. For general G we do not see how to use more than two blocks: the entries further from the diagonal must solve equations with obstructions in the second cohomology. Two blocks of different sizes give a smaller constant than 1/4. *What would revive it:* a way to correct the second order terms at small rank. We do not know an infinite group with b(G) < beta(G).

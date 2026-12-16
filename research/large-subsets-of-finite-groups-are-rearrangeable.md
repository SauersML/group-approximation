---
rg: 2
id: large-subsets-of-finite-groups-are-rearrangeable
kind: claim
title: "Every sufficiently large set of nonidentity elements of a finite group can be ordered such that all its partial products are different (Kuang and Wang)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Peiru Kuang and Yan Wang, [*Graham's rearrangement conjecture in finite groups*](https://arxiv.org/abs/2612.02209), arXiv 2612.02209v1, 1 December 2026, Theorem 1.4 and Corollary 1.5.

**Statement.** There is an absolute constant `n_0` such that for every finite group `G` and every set `S` of `n ≥ n_0` elements of `G` without the identity there is an ordering `s_1, ..., s_n` of `S` for which the products `s_1, s_1 s_2, ..., s_1 s_2 ... s_n` are pairwise different. So the Cayley digraph of `G` with respect to `S` contains a directed path of length `n - 1` whose edges are labelled by different elements of `S`.

**The question it answers.** Graham asked this in 1971 for cyclic groups of prime order; there it is known for all large primes, by Pham and Sauermann with earlier work. For finite abelian groups Kuang and Wang had proved the theorem before. For small sets it is open in general.

**What it gives us.** No page here uses it yet. The proof uses return probabilities of random walks and the growth of balls in Cayley digraphs.

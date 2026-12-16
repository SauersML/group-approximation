---
rg: 2
id: higman-embedding-keeps-homology-above-degree-two
kind: claim
title: "Every countable recursively presented group sits in a two-generator finitely presented group so that homology is injective in all degrees from 3 on"
distinct_from:
  higman-rope-trick-group-is-never-fp3: that says the finitely presented group produced by Higman's rope trick is not of type FP_3 (for an infinite group with at least one relation); this says the same construction loses no homology of the embedded group in degrees at least 3.
---

Let `C` be a group with a recursive presentation on a finite or countable set of generators. Then there are a finitely presented group `W` with two generators and an injective homomorphism `C → W` such that

    H_n(C; A) → H_n(W; A)   is injective for every n ≥ 3 and every abelian group A (trivial action).

**Why.** On its way into `W` the group `C` passes through three HNN extensions. Two of them have free associated subgroups. The third, the rope trick, is taken along an amalgam `F *_N F` of free groups over a free group, which has no homology from degree 3 on. By the long exact sequence nothing can die there.

**Degree 2 is impossible in general.** `H_2(W; Q)` has finite dimension for finitely presented `W`, while `H_2(C; Q)` can have infinite dimension, for instance for `C` a free product of infinitely many copies of `Z^2`.

**Who can use it.** Anybody who wants one finitely presented group that carries the homology of all of them, in high degrees; see `one-fp-group-tests-the-novikov-conjecture`. A class of degree 1 or 2 is first moved up by a product with a torus.

**Earlier work.** The construction is Higman's. That finitely presented groups realise prescribed homology was shown by Baumslag, Dyer and Miller (*On the integral homology of finitely presented groups*, 1981), which we have not read; Bridson ([arXiv:1907.08072](https://arxiv.org/abs/1907.08072)) uses doubles along a recursively presented subgroup. One web search on 16 December 2026 (excerpts only) showed no statement like this one; experts may well know it.

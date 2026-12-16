---
rg: 2
id: simple-marked-groups-are-borel-pi2-complete
kind: claim
title: For every n at least 2 the simple groups form a Pi^0_2-complete subset of the Polish space of n-generated marked groups
distinct_from:
  simplicity-of-fp-groups-is-pi2-complete: that is about finite presentations and many-one reductions, and rests on the Boone-Higman theorem; this is about Borel complexity in the space of marked groups, with continuous reductions, and uses only published results on hyperbolic groups.
  fp-simple-groups-are-isolated: that says that finitely presented simple groups are isolated points; this is about the set of all simple marked groups.
---

Let `𝒢_n` be the space of `n`-generated marked groups `(G,(x_1,…,x_n))`, with the topology of the space of normal subgroups
of the free group `F_n` inside `2^(F_n)`. It is a compact zero-dimensional Polish space. A subset is `Π^0_2`-complete if it
is `G_δ` and every `G_δ` subset of a zero-dimensional Polish space is a continuous preimage of it.

**Statement.** For every `n >= 2` the set of simple groups in `𝒢_n` is `Π^0_2`-complete. In particular it is not `F_σ`.

**Where the question comes from.** M. G. Benli and B. Kaya, *Descriptive complexity of subsets of the space of finitely
generated groups*, [arXiv:1909.11163v2](https://arxiv.org/abs/1909.11163v2), p. 12, Section 3.5.1: "the set of simple groups
in `𝒢_n` is in `Π^0_2`. We conjecture that this set is indeed `Π^0_2`-complete. While we were not able to prove this, one can
easily show that this set is not in `Σ^0_1` or `Π^0_1`". The paper appeared in Expositiones Mathematicae 40 (2022),
1116--1134. The wording and the page are those of the arXiv version.

**The other properties in their question** (p. 15) are settled in `amenable-hopfian-cohopfian-groups-are-borel-pi2-complete`.

**Credit.** The substance is in A. Minasyan, D. Osin and S. Witzel, *Quasi-isometric diversity of marked groups*, J. Topology
14 (2021), 488--503, [arXiv:1911.01137v3](https://arxiv.org/abs/1911.01137v3), Proposition 1.3: simplicity is generic in the
closure of the hyperbolic groups with trivial finite radical. The deduction is a few lines, and it may be known to experts.
Searches on 2026-12-15, also for papers that cite either of the two, found none that states it. **Nothing unrefereed is
used:** the inputs are the paper of Minasyan, Osin and Witzel, Osin's Theorem 2.9 (Ann. Pure Appl. Logic 172 (2021), 102915),
Wadge's theorem and Baire's theorem. The claim does not depend on the Boone--Higman conjecture. The argument itself was
checked by an AI referee only.

**Related work.** I. Goldbring, S. Kunnawalkam Elayavalli and Y. Lodha, *Generic algebraic properties in spaces of enumerated
groups*, [arXiv:2006.14048](https://arxiv.org/abs/2006.14048), Proposition 3.4.5 and Remark 3.4.6, show that simplicity is a
`G_δ` property and generic in suitable classes of enumerated groups. They do not state completeness. *Quotient codings and
the descriptive complexity of algebraic and analytic structures*, [arXiv:2604.15843](https://arxiv.org/abs/2604.15843) (April
2026), Section 12.1, gives the upper bound `Π^0_2` for simple groups as quotients of the free group of countable rank, and no
lower bound.

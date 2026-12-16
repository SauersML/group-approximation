---
rg: 2
id: simplicity-of-fp-groups-is-pi2-complete
kind: claim
title: The set of finite presentations of simple groups is Pi^0_2-complete
distinct_from:
  simplicity-of-finite-presentations-arithmetical-position: that gives the upper bound, hardness for Sigma^0_1 and a conditional collapse, and leaves the exact level open; this settles the exact level.
  boone-higman-is-equality-of-two-sigma-3-index-sets: that is about which groups embed in finitely presented simple groups; this is about which finite presentations define simple groups.
  trivial-and-simple-fp-groups-are-inseparable: that says that simple groups cannot be told from the trivial group; this gives the exact complexity of simplicity among all finite presentations.
---

Let `SIMPLE_fp` be the set of (codes of) finite presentations whose group is simple, that is, nontrivial without normal
subgroups other than the trivial group and the whole group.

**Statement (given the OpenAI preprint's proof of the Boone--Higman conjecture).** `SIMPLE_fp` is `Π^0_2`-complete under
many-one reductions. The same holds for the set of finite presentations of infinite simple groups. More precisely, for every
`Π^0_2` set `A` there is a computable function `n ↦ P_n` into finite presentations such that
- if `n ∈ A`, the group of `P_n` is infinite and simple;
- if `n ∉ A`, the group of `P_n` has a normal subgroup, the normal closure of one element, that is neither trivial nor the
  whole group.

**Consequences.**
1. `SIMPLE_fp` is not computably enumerable, not co-enumerable, and not `Σ^0_2`.
2. By item 3 of `simplicity-of-finite-presentations-arithmetical-position`, the Kuznetsov profiles of the finitely presented
   simple groups have no uniform recursive bound.

**Where the question comes from.**
- C. F. Miller III, *Decision problems for groups: survey and reflections* (1992), p. 20, table of Markov properties: "being
  simple ? (≤ Π^0_2)".
- M. Chiodo, *On torsion in finitely presented groups*, [arXiv:1107.1489v4](https://arxiv.org/abs/1107.1489v4), Problem 2,
  item 3, among the properties whose positions "have not been fully determined": "Simple: Known to have a Π^0_2 description".
- E. Rauzy, *Remarks and problems about algorithmic descriptions of groups*,
  [arXiv:2111.01190v2](https://arxiv.org/abs/2111.01190v2), Problem 62, asks for a proof that being simple is not
  semi-decidable from finite presentations. His *Computable analysis on the space of marked groups*,
  [arXiv:2111.01179v6](https://arxiv.org/abs/2111.01179v6), Proposition 8.4, derives this from the Boone--Higman conjecture.
  So it was known that the conjecture implies that `SIMPLE_fp` is not computably enumerable. That its complement is not
  computably enumerable follows from the Adian--Rabin theorem. That `SIMPLE_fp` is not `Σ^0_2` is in neither source.

These were read on 2026-12-15. A search on that day found no paper that settles the exact level. M. G. Benli and B. Kaya,
[arXiv:1909.11163v2](https://arxiv.org/abs/1909.11163v2), Section 3.5.1, conjecture that the simple groups form a
`Π^0_2`-complete subset of the space of marked groups. That is a different statement, about Borel complexity: see
`simple-marked-groups-are-borel-pi2-complete`.

**State of checking (2026-12-15).** It rests on the authors' proof in an unrefereed OpenAI preprint of 23 September 2026 (see
`boone-higman-conjecture`). That proof is not ours. It was checked here by AI referees only, and we have not built the
authors' Lean proof. The preprint does not contain the statement here. Its derivation from the preprint's construction is
this project's own, checked by AI referees only.

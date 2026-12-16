---
rg: 2
id: trivial-and-simple-fp-groups-are-inseparable
kind: claim
title: No algorithm tells finite presentations of infinite simple groups from finite presentations of the trivial group
distinct_from:
  simplicity-of-fp-groups-is-pi2-complete: that is the exact complexity of simplicity among all finite presentations; there the groups on the negative side are not trivial. This is a promise problem in which every group is trivial or infinite simple.
  simplicity-of-finite-presentations-arithmetical-position: that reduces triviality to simplicity by V x G; there the groups on the negative side are neither trivial nor simple.
---

**Statement (given the OpenAI preprint's proof of the Boone--Higman conjecture).** There is a computable function that
assigns to every Turing machine `m` (started on the empty tape) a finite presentation `S_m` such that
- if `m` halts, the group of `S_m` is trivial;
- if `m` does not halt, the group of `S_m` is infinite and simple.

**Consequences.**
1. Let `𝒳` be a class of groups that contains all infinite finitely presented simple groups and not the trivial group. Then
   the set of finite presentations of groups in `𝒳` is not computably enumerable. So "simple", "infinite and simple", "simple
   or infinite", and "nontrivial and isolated" are not semi-decidable from finite presentations.
2. **The word problem is not uniform on isolated groups.** A group is isolated if it is an isolated point of the space of
   marked groups. All finite groups and all finitely presented simple groups are isolated. So no algorithm solves the word
   problem uniformly for all finite presentations of isolated groups: it would decide whether all generators of `S_m` are
   trivial. This holds already for the class of the trivial group and the infinite finitely presented simple groups. For
   simple groups alone there is a uniform algorithm (Kuznetsov).

**Where the question comes from.** E. Rauzy, *Computable analysis on the space of marked groups*,
[arXiv:2111.01179](https://arxiv.org/abs/2111.01179), section on isolated groups, read 2026-12-15: "It would be very
interesting to prove that the trivial group is unrecognizable from simple groups, from the finite presentation description.
This would prove both that the word problem is not uniform on all isolated groups, and that the set of finite presentations
of simple groups is not c.e." A search on 2026-12-15 found no later paper that proves it.

**What was known, and what remains.** Consequence 1 for the class of simple groups alone was derived from the Boone--Higman
conjecture by Rauzy (Proposition 8.4 there, by a time complexity argument). His Conjecture 8.2, that isolated groups are not
semi-decidable from finite presentations, is not settled here: all groups `S_m` are isolated, and "nontrivial and isolated"
is a different class.

**State of checking (2026-12-15).** It rests on the authors' proof in an unrefereed OpenAI preprint of 23 September 2026 (see
`boone-higman-conjecture`). That proof is not ours. It was checked here by AI referees only, and we have not built the
authors' Lean proof. The preprint does not contain the statement here. Its derivation from the preprint's construction is
this project's own, checked by AI referees only.

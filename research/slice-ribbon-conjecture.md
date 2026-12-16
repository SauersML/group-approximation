---
rg: 2
id: slice-ribbon-conjecture
kind: claim
title: Every smoothly slice knot in the 3-sphere is ribbon
root: true
---

Let `K` be a knot in `S^3`. If `K` bounds a smoothly embedded disk in `B^4`, then `K` bounds a
smoothly embedded disk in `B^4` on which the radial function has no interior local maximum.
The converse is immediate. This is Fox's question, Problem 1.33 on Kirby's list.

**Status, checked 2026-12-15: open.** No proof and no counterexample was found.

- Special cases do not imply this claim, so they are not routes into it. Settled in this graph:
  `slice-ribbon-for-three-strand-pretzel-knots`.
- Four-strand pretzel knots: only `P(2n, m, -(2n±1), -m)` are left. Infinitely many of them are shown
  not slice in `even-order-primes-obstruct-mutant-pretzel-sliceness`,
  `seven-obstructs-mutant-pretzel-sliceness` and `small-primes-obstruct-mutant-pretzels-for-large-n`.
  The rest are undecided there.
- Two-bridge knots: P. Lisca, as cited in arXiv:0706.3398, Section 1.
- Candidate counterexample: T. Oliveira-Smith, arXiv:2603.23717 (24 March 2026), abstract: the
  knot `18_nh00000601` "is not known to be ribbon, is slice in the standard 4-ball", and it
  bounds a fibered handle-ribbon disk in `B^4`. Read from the abstract only.

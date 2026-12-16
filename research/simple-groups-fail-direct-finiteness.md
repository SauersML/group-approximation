---
rg: 2
id: simple-groups-fail-direct-finiteness
kind: claim
title: One finitely generated simple Kazhdan group fails direct finiteness in every positive characteristic, and finitely presented simple groups fail it one prime at a time
distinct_from:
  fg-simple-kazhdan-groups-are-surjunctive: that is the positive statement for the whole class, now refuted by this one.
  one-host-fails-surjunctivity-at-every-alphabet-size: that is about finitely presented hosts that are far from simple; this is about simple groups, one of them Kazhdan.
  leavitt-unit-group-algebra-not-directly-finite: that asks for the failure on one named simple group, the binary Leavitt unit group, which stays open.
  countable-group-embeds-in-fg-simple-kazhdan-group: that is the embedding theorem used here.
---
**ESTABLISHED** by `simple-groups-fail-direct-finiteness-proof`.

1. There is a finitely generated infinite simple group `Q` with property (T) such that `F_p[Q]` is not directly finite for every
   prime `p`. `Q` has an injective, non-surjective cellular automaton at every alphabet size `m >= 2`.
2. For every prime `p` there is a finitely presented infinite simple group `S_p` such that `F_p[S_p]` is not directly finite. So
   `S_p` is not surjunctive and not sofic.

The groups come from embedding theorems and are not explicit. Nothing is said about named simple groups such as Thompson's `V`,
the Brin–Thompson group `2V` or the binary Leavitt unit group. Whether one finitely presented simple group works for all primes
is not decided here. It would follow from `all-hyperbolic-groups-lie-in-one-fp-simple-group`, which is open.

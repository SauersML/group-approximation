---
rg: 2
id: one-host-fails-surjunctivity-at-every-alphabet-size
kind: claim
title: One two-generator finitely presented torsion-free group fails direct finiteness in every positive characteristic and surjunctivity at every alphabet size
distinct_from:
  some-group-is-not-surjunctive: that is the bare existence of one strict automaton; this is one group with a strict automaton at every alphabet size from two on.
  direct-finiteness-fails-in-every-positive-char: there the group depends on the prime; here one group serves all primes, at the price of hyperbolicity.
  gottschalk-surjunctivity-fixed-two-generator-tester: that proves that one group decides the conjecture; this says how it decides it, size by size.
  ec-groups-share-the-nonsurjunctive-alphabet-sizes: that proves that existentially closed groups fail at the same sizes as all groups together; this finds that set of sizes.
---
**ESTABLISHED** by `one-host-fails-surjunctivity-at-every-size-proof`.

For a group `K` let `NS(K)` be the set of `n >= 2` such that some injective, non-surjective cellular automaton on `A^K` exists
with `|A| = n`.

1. There is a two-generator finitely presented torsion-free group `E` such that `F_p[E]` is not directly finite for every
   prime `p`, and `NS(E) = {2, 3, 4, ...}`.
2. For every group `K` that contains all finitely presented torsion-free groups, `F_p[K]` is not directly finite for every prime
   `p`, and `NS(K) = {2, 3, 4, ...}`. One example is the fixed
   two-generator finitely presented host `U` of `gottschalk-surjunctivity-fixed-two-generator-tester`.
3. `NS(K) = {2, 3, 4, ...}` for every existentially closed group `K`.

So Gottschalk's conjecture fails at every alphabet size `n >= 2`.

The input is the theorem of Mghirbi and Douglas (for `p = 2`, OpenAI). What is added is only the assembly in one group. Which
sizes fail over one *given* group, for example a hyperbolic one, is not decided here.

---
rg: 2
id: one-host-fails-surjunctivity-at-every-size-proof
kind: route
title: Put the groups G_p for all primes p into one finitely presented host and multiply alphabets
target: one-host-fails-surjunctivity-at-every-alphabet-size
requires:
  - direct-finiteness-fails-in-every-positive-char
  - stable-finiteness-failure-refutes-surjunctivity
  - strict-rule-pairs-pass-to-product-alphabets
  - two-generator-fp-torsion-free-universal-whitehead-container
  - whitehead-universal-finitely-presented-container
  - ec-groups-share-the-nonsurjunctive-alphabet-sizes
  - universal-all-group-subgroup-colimit-class-tester
  - gottschalk-surjunctivity-fixed-two-generator-tester
---
Let `K` be a group that contains every finitely presented torsion-free group.

1. **Direct finiteness.** Let `p` be a prime. The first premise gives a finitely presented torsion-free `G_p` and `a, b` in
   `F_p[G_p]` with `ab = 1` and `ba != 1`. Since `G_p` embeds in `K`, `F_p[G_p]` is a unital subring of `F_p[K]`. So `F_p[K]`
   is not directly finite.
2. **Prime sizes.** The second premise with `n = 1` gives an injective, non-surjective automaton over `K` on `p` symbols.
3. **All sizes.** Let `m >= 2`, let `p` be a prime divisor of `m`, and let `B` have `m/p` elements. By the third premise, a
   group that is not surjunctive over `F_p` is not surjunctive over `F_p x B`, which has `m` elements. The automaton acts as
   before on the first coordinate and as the identity on the second. So `NS(K) = {2, 3, 4, ...}`.
4. **The hosts.** `E` is the group of the fourth premise. It is two-generated, finitely presented and torsion-free, and
   contains every countably generated recursively presented torsion-free group. The host `U` is the group of the fifth
   premise, which contains every countably generated recursively presented group. The proofs of the last two premises fix this
   same `U`.
5. **Existentially closed groups.** By the sixth premise, `NS(K)` for such `K` is the union of `NS(G)` over all groups `G`. By
   3 that union is `{2, 3, 4, ...}`.

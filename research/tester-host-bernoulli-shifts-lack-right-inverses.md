---
rg: 2
id: tester-host-bernoulli-shifts-lack-right-inverses
kind: claim
title: Over a finitely presented group with zero Rokhlin supremum, no nontrivial finite-base Bernoulli shift has approximate right inverses, and its automorphisms are never dense among its endomorphisms
distinct_from:
  spectral-gap-refutes-exactification-on-nonamenable-groups: that proves the failure above entropy log 4 on every nonamenable group; this is the failure at every positive entropy over particular groups, where all nontrivial Bernoulli shifts are isomorphic.
  nonamenable-bernoulli-automorphisms-never-dense: that asks for the failure at every entropy on every nonamenable group; this has it over particular groups only.
  burton-group-has-all-bernoulli-shifts-isomorphic: that gives the isomorphisms; this says what they imply for endomorphisms.
---
**ESTABLISHED** by `tester-host-bernoulli-shifts-lack-right-inverses-proof`. It is a short consequence of three results. The reader
of `spectral-gap-refutes-exactification-on-nonamenable-groups` noted the main step independently (2026-12-16); this page has had no
reader of its own.

Notation as in `bernoulli-isomorphism-from-approximate-right-inverses` and `iid-density-iff-collapse-and-endomorphism-density`:
`X_λ` is the Bernoulli shift with base `(L, λ)`, ARI means that every endomorphism `φ` has endomorphisms `ζ` with `φ ∘ ζ` as close
to the identity as we like, and DENSE means that the automorphisms are dense among the endomorphisms.

Let `U` be the two-generator finitely presented host of `gottschalk-surjunctivity-fixed-two-generator-tester`. Its Rokhlin supremum
is `0` (`tester-host-has-zero-rokhlin-entropy`). Let `(K, κ)` and `(L, λ)` be finite bases of positive entropy.

1. `X_λ` over `U` does not have ARI, and not DENSE.
2. The generating partitions are not dense in `Ind_λ(X_κ)`, whether the two entropies are equal or not.

So these three claims, which speak about all groups with zero supremum, are false:

- `iid-generators-dense-at-zero-rokhlin-supremum`,
- `zero-supremum-bernoulli-automorphisms-dense-in-endomorphisms`,
- `zero-supremum-endomorphisms-have-approximate-right-inverses`.

Items 1 and 2 hold in the same way over the group `N x (Z/2 wr Z)` of Burton's theorem and over every countable group that contains it.

**Reading.** Over `U` all nontrivial Bernoulli shifts are isomorphic, and still an endomorphism need not be close to an automorphism.
So the isomorphisms of Burton's theorem do not come from a density of this kind.

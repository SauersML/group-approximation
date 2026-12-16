---
rg: 2
id: op-sl-z-tower-rokhlin-zero-or-infinite-proof
kind: route
title: Put diagonal sign matrices next to a fixed block; they lift to finite subgroups that avoid the kernel, commute with the block and divide the Rokhlin supremum
target: op-sl-z-tower-rokhlin-zero-or-infinite
requires:
  - op-sl-z-compatible-persistent-extensions
  - op-deligne-tower-rokhlin-zero-or-infinite
  - seward-per-group-rokhlin-entropy-of-bernoulli-shifts
  - bernoulli-rokhlin-maximality-passes-to-subgroups
  - bernoulli-rokhlin-deficit-has-a-finitary-witness
  - positive-rokhlin-entropy-action-gives-positive-supremum
---

**Two facts.**

- **(i)** If `H` is an infinite subgroup of a countable group `G`, then `h_sup(G) <= h_sup(H)`. For a uniform base `L` with `r` points,
  `h_G(L^G) <= h_H(L^H)` by `bernoulli-rokhlin-maximality-passes-to-subgroups`, and Seward's formula `h_G(L^G) = min{log r, h_sup(G)}`
  (`seward-per-group-rokhlin-entropy-of-bernoulli-shifts`) turns this into `min{log r, h_sup(G)} <= min{log r, h_sup(H)}` for every `r`.
- **(ii)** If `N` is a finite normal subgroup of a countably infinite group `W`, then `|N| h_sup(W) <= h_sup(W/N)`. This is item 1 of
  `op-deligne-tower-rokhlin-zero-or-infinite`.

**Item 1.** By item 3 of `op-sl-z-compatible-persistent-extensions`, `E_(a+b)` contains a copy of `E_a × F`, where `F` is isomorphic to the group `D'_b` of diagonal sign
matrices of determinant 1 that are `1` in the first `a` places. So `|F| = 2^(b-1)`. By (i), and by (ii) for `N = 1 × F`,

`h_sup(E_(a+b)) <= h_sup(E_a × F) <= |F|^(-1) h_sup(E_a)`.

**Items 2 and 3.**

- **(a) implies (b).** By Seward's formula, `h_sup(G) = ∞` holds exactly when `h_G(L^G) = log |L|` for every finite uniform base `L`. In this form Rokhlin-maximality passes to
  directed unions (`bernoulli-rokhlin-deficit-has-a-finitary-witness`).
- **(b) implies (c).** The Bernoulli shift of `E_∞` with base `{0,1}` is free and ergodic, and by Seward's formula its entropy is `log 2`.
- **(c) implies (a), and item 3.** Suppose that `h_sup(E_a)` is finite for some `a >= 3`. By item 1, `h_sup(E_d)` tends to `0` exponentially in `d`. By (i),
  `h_sup(E_∞) <= h_sup(E_d)` for all `d`, so `h_sup(E_∞) = 0`. By `positive-rokhlin-entropy-action-gives-positive-supremum` no free ergodic action of `E_∞` has positive
  Rokhlin entropy, so (c) fails. If (a), (b) and (c) fail, then `h_sup(E_a)` is finite for some `a >= 3`, and item 3 follows.

The union of the `Lambda_d` is a directed union of residually finite groups, so it is sofic. QED

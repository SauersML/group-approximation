---
rg: 2
id: central-prime-free-hyperbolic-from-no-finite-quotients
kind: route
title: "A hyperbolic group without finite quotients has only trivial finite images"
target: hyperbolic-finite-images-exclude-a-central-prime
requires:
  - hyperbolic-group-without-finite-quotients
---

Let `H` be an infinite hyperbolic group with no nontrivial finite quotient (`hyperbolic-group-without-finite-quotients`). It is non-elementary, because infinite elementary groups are residually finite. Every homomorphism `rho` from `H` to a finite group has trivial
image, so the center of `rho(H)` has order 1, which is prime to every prime `p`.

This settles existence only. It uses the hyperbolic groups of 2026 that are not residually finite, so it is no separate evidence for `non-residually-finite-hyperbolic-group`. The question for one explicit residually finite input, such as a quaternionic lattice, is not touched.

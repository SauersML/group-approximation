---
rg: 2
id: hyperbolic-group-with-few-averages-onto-a-free-module
kind: claim
title: "For every prime p there are a hyperbolic group D and fewer than m l^2 subgroups (Z/l)^2 of D whose averages P_v give a surjection from the sum of the F_q[D] P_v onto F_q[D]^m (Jaikin-Zapirain)"
distinct_from:
  direct-finiteness-fails-in-every-positive-char: "That says that two elements of a group algebra are inverse to each other on one side only. This is about modules given by averages over finite subgroups: a few of them map onto a free module that is too large for them."
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of A. Jaikin-Zapirain and not a result of this repository: *A note on OpenAI's construction of counterexamples to Kaplansky's direct-finiteness conjecture*, [arXiv:2611.08268](https://arxiv.org/abs/2611.08268), Corollary 3.7. The construction extends one of OpenAI in characteristic two.

**Statement.** For every prime `p` there are a power `q` of `p`, a prime `l != p`, a hyperbolic group `D`, an integer `m >= 1`, and subgroups `K_v` of `D`, each isomorphic to `(Z/l)^2`, where `v` runs through a finite set with fewer than `m l^2` elements, such that for the averages

    P_v = l^-2 sum_{g in K_v} g   in F_q[D]

there is a surjective homomorphism of left modules from the direct sum of all `F_q[D] P_v` onto `F_q[D]^m`.

**Why this is strange.** `F_q[D] P_v` should have the size `1/l^2`, one part in `|K_v|` of the free module. So the left side has a size below `m`, and it maps onto a module of size `m`. Over the complex numbers this is impossible. It follows that `D` is not sofic.

**What it gives us.** Infinitely many finite 3-dimensional polyhedra with the same hyperbolic fundamental group that dominate each other, no two of them homotopy equivalent: `mutual-domination-without-homotopy-equivalence-dim-3`.

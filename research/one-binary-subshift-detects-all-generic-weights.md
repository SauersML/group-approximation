---
rg: 2
id: one-binary-subshift-detects-all-generic-weights
kind: claim
title: "Reported: for every 0 < h < log 2 there is a topologically mixing subshift of {-1,1}^Z of entropy h that detects every nontrivial bounded weight with limiting block frequencies but is orthogonal to the signs of cos(2πn log n), so it is not Bohr chaotic (Pouly)"
---
**Source.** Brice Pouly, *Bohr chaos and the weights detected by generic orbits*, [hexagonmath.org 2612.02319v1](https://hexagonmath.org/abs/2612.02319v1), 15 December 2026, Theorems 1.1 and 1.2.

**Status.** Reported; a preprint. We have not checked the proof. The paper says that OpenAI language models gave substantial assistance with research, proofs and writing, and: "No part is claimed to have been verified and understood by a human."

## Statement

A *system* is a compact metric space `X` with a continuous map `S : X → X`. It *detects* a bounded real sequence `a = (a_n)`, a *weight*, if for some `x ∈ X` and some continuous `f : X → R` the averages `(1/N) Σ_(n<N) a_n f(S^n x)` have a positive upper limit. Otherwise it is *orthogonal* to `a`. A weight is *nontrivial* if the upper limit of the averages of `|a_n|` is positive. A system is *Bohr chaotic* if it detects every nontrivial bounded weight. A point `x` of a system is *generic* if for every continuous `f : X → R` the averages of `f(S^n x)` converge. A weight `a` is *generic* if for every `k ≥ 1` and every continuous function `f` of `k` real variables the averages of `f(a_n, ..., a_(n+k-1))` converge.

**Theorem 1.1.** For every `0 < h < log 2` there is a topologically mixing subshift `X ⊂ {-1, 1}^Z` of topological entropy `h` in which every point is generic and such that the following are equivalent for every bounded weight `a`.

1. Some generic point of some system detects `a`.
2. For some `x ∈ X` the averages of `a_n x_n` do not tend to 0.

In particular `X` detects every nontrivial generic weight. It is orthogonal to the weight `u_n = sgn cos(2πn log n)`.

**Theorem 1.2, in part.** For every `0 < h ≤ ∞` there is a topologically mixing homeomorphism of entropy `h` that is orthogonal to `u` and in which every probability-preserving automorphism whose ergodic components have entropy at most `h` occurs, up to isomorphism, as an invariant measure.

## What it answers

By the source these are negative answers to three questions of M. Tal: it is not enough for Bohr chaos to test the generic points of ergodic shift measures; a necessary condition of Tal in terms of ergodic joinings is not sufficient; and a system that contains copies of all automorphisms of smaller entropy need not be Bohr chaotic.

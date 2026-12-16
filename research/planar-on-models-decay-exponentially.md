---
rg: 2
id: planar-on-models-decay-exponentially
kind: claim
title: "For n >= 3 the spin correlations of the classical O(n) model on the square lattice decay exponentially at every positive temperature (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Exponential decay in two-dimensional classical O(n) models*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Exponential-decay-in-two-dimensional-classical-On-models-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** Let `n >= 3` and `β > 0`. There are constants `A` and `m > 0` with the following property. Let `G` be a finite subgraph of the square lattice with its nearest-neighbour edges, and give every edge `xy` a strength `b_xy` between 0 and `β`. Put a unit vector `σ_x` of `R^n` at every vertex, with density proportional to `exp(Σ b_xy σ_x · σ_y)`. Then the expectation of `σ_x · σ_y` lies between 0 and `A exp(-m |x - y|)` for all vertices `x, y`.

**The case n = 4.** OpenAI, [*Sharp mass bounds for the two-dimensional O(4) model*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Sharp-mass-bounds-for-the-two-dimensional-O4-model-September-23-2026/paper.pdf), 23 September 2026: at every `β > 0` the model on periodic squares has one local limit, and its full transfer gap, which controls all local observables and not only the spins, is positive (Corollary 1.2). For large `β` this gap lies between two constant multiples of `√β e^{-πβ}` (Theorem 1.1).
The exact leading term is in a later paper: OpenAI, [*Exact mass asymptotics for the two-dimensional O(4) lattice model*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Exact-mass-asymptotics-for-the-two-dimensional-O4-lattice-model-October-5-2026/exact-mass-o4.pdf), 5 October 2026.

**The question it answers.** Whether for `n >= 3` the decay is exponential at every positive temperature, as Polyakov's argument predicts; Aru, Garban and Sepúlveda recorded it as open in 2025. It was known at high temperature (Aizenman and Simon) and for a large number `n` of components (Kupiainen). For `n = 2` it is false: Fröhlich and Spencer proved a polynomial lower bound at low temperature.

**What it gives us.** No page of ours uses the theorem yet.

**What it leaves open.** How the decay rate behaves at low temperature for `n` other than 4, and the uniqueness of the Gibbs state in the infinite plane: the first paper says that it does not settle them. For `n = 3` a later paper constructs, according to its abstract, a continuum limit with a positive mass gap: OpenAI, [*The canonical massive continuum limit of the two-dimensional O(3) model*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-canonical-massive-continuum-limit-of-the-two-dimensional-O3-model-October-4-2026/massive-continuum-o3.pdf), 4 October 2026.

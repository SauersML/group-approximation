---
rg: 2
id: yau-nodal-upper-bound-fails-for-smooth-metrics
kind: claim
title: "Every C^infinity neighbourhood of the round metric on S^3 contains a metric with Laplace eigenfunctions whose nodal area over sqrt(eigenvalue) is unbounded (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Smooth counterexamples to Yau’s nodal upper bound in dimensions three and four*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Smooth-counterexamples-to-Yaus-nodal-upper-bound-in-dimensions-three-and-four-September-23-2026/paper.pdf), 23 September 2026, Theorems 1.1 and 1.2.

**Statement.** For a closed Riemannian manifold of dimension `d` let `N(u)` be the `(d-1)`-dimensional Hausdorff measure of the zero set of a real eigenfunction `u` of the Laplace operator with eigenvalue `λ > 0`.

- Every neighbourhood of the round metric on the three-sphere, in the `C^∞` topology, contains one smooth metric with eigenfunctions `u_j` such that `λ_j → ∞` and `N(u_j)/√λ_j → ∞`.
- There is also a smooth metric with this property on `S^2 x T^2`.

**A power more, from dimension five on.** OpenAI, [*Power-law violations of Yau's nodal upper bound*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Power-law-violations-of-Yaus-nodal-upper-bound-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1: there are a smooth metric on `S^4 x S^1`, a number `ε > 0` and eigenfunctions with `λ_j → ∞` and `N(u_j)/λ_j^{1/2+ε} → ∞`. Products with a fixed closed manifold give the same in every higher dimension.

**On surfaces the bound holds.** OpenAI, [*Sharp nodal length on smooth surfaces*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Sharp-nodal-length-on-smooth-surfaces-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1: for every closed connected smooth Riemannian surface there is a constant `C` with `N(u) <= C √λ` for all real eigenfunctions with eigenvalue `λ > 0`.

**The question it answers.** Yau's conjecture that `N(u)` lies between two constant multiples of `√λ`, where the constants depend on the manifold and its metric. For real-analytic metrics it is a theorem of Donnelly and Fefferman. For smooth metrics the lower bound was known (Brüning for surfaces, Logunov in every dimension), and as upper bounds a power of `λ` from dimension three on (Logunov) and `λ^{3/4 - β}` for surfaces (Logunov and Malinnikova). So the lower bound stands, and the
upper bound holds for surfaces and fails for smooth metrics in dimension three.

**What it gives us.** No page of ours uses the theorem yet.

**What it leaves open.** Whether a bound `λ^{1/2+ε}` for every `ε > 0` holds in dimensions three and four: the paper says that it does not assert an excess by a power there.

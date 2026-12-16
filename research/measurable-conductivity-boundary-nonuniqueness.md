---
rg: 2
id: measurable-conductivity-boundary-nonuniqueness
kind: claim
title: "On a ball in R^3 there are two different bounded measurable scalar conductivities with positive lower bound and the same full Dirichlet-to-Neumann map (OpenAI)"
distinct_from:
  metric-and-connection-from-one-boundary-patch: "there the unknown metric and connection are smooth and are determined up to the natural changes; here the unknown scalar function is only measurable and is not determined"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Nonuniqueness for Bounded Measurable Scalar Conductivities in Three Dimensions*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Nonuniqueness-for-Bounded-Measurable-Scalar-Conductivities-in-Three-Dimensions-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** For a bounded measurable real function `γ >= c > 0` on a bounded connected Lipschitz domain `Ω` and a boundary value `f` in `H^{1/2}(∂Ω)`, let `u_f` be the weak solution of `div(γ ∇u) = 0` with trace `f`. The Dirichlet-to-Neumann map `Λ_γ` sends `f` to the current `γ ∂u_f/∂n` through the boundary, in the weak sense. There are two such functions `γ_0, γ_1` on the ball of radius 3 in `R^3` that differ on a set of positive measure, are both equal to 1 near the boundary, and have `Λ_{γ_0} = Λ_{γ_1}`.

**In every domain.** Corollary 1.2 of the paper: for every bounded connected Lipschitz domain in `R^3` and every `m >= 1` there are `2^m` pairwise different such conductivities with one common Dirichlet-to-Neumann map. The upper and lower bounds do not depend on the domain or on `m`.

**The question it answers.** Calderón's uniqueness question for scalar conductivities that are only measurable, bounded and bounded away from zero. The answer is no in dimension three. In the plane it is yes, on simply connected domains (Astala and Päivärinta). In every dimension at least three it is yes for smooth conductivities (Sylvester and Uhlmann) and for Lipschitz ones (Caro and Rogers), and in dimensions three and four for those in `W^{1,n}` (Haberman).

**What it gives us.** No page of ours uses the theorem yet.

**What it leaves open.** Dimensions four and higher: the paper says that it does not assert a construction in every higher dimension.

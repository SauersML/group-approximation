---
rg: 2
id: katok-entropy-rigidity-holds
kind: claim
title: "A closed negatively curved manifold of dimension at least three whose Liouville entropy equals its topological entropy is locally symmetric (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Entropy equality and local symmetry in negative curvature*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Entropy-equality-and-local-symmetry-in-negative-curvature-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** Let `M` be a closed connected smooth Riemannian manifold of dimension at least three with negative sectional curvature. The entropy of the geodesic flow for the normalized Liouville measure equals the topological entropy of the flow if and
only if the curvature tensor is parallel, that is, if and only if the universal cover is a symmetric space of rank one up to scale.

**The question it answers.** Katok's entropy rigidity conjecture. Katok proved it for surfaces, and in higher dimension for metrics conformal to a locally symmetric one. Humbert proved it for metrics close to a real or complex hyperbolic one, after work of Flaminio near real hyperbolic metrics.

**What it gives us.** If a closed manifold `M` of dimension at least three has no locally symmetric metric, then for every metric of negative curvature on `M` the Liouville entropy is strictly smaller than the topological entropy. The negatively curved
manifolds of Gromov and Thurston, in each dimension at least four, are such `M`. The same would hold for a closed negatively curved manifold whose group is not linear, for instance not residually finite; no such manifold is known to us, see
`closed-negatively-curved-manifold-group-not-rf`.

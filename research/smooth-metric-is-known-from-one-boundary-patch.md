---
rg: 2
id: smooth-metric-is-known-from-one-boundary-patch
kind: claim
title: "On a compact connected manifold of dimension at least three, electrical measurements on one open piece of the boundary determine a smooth Riemannian metric up to a change of coordinates that fixes this piece (OpenAI)"
---
**ESTABLISHED (literature import)** by `smooth-metric-is-known-from-one-boundary-patch-via-openai`. The theorem is due to
OpenAI, [*Smooth anisotropic uniqueness in the Calderón problem from one boundary patch*](https://github.com/openai/math/tree/main/preprints/Smooth-Anisotropic-Uniqueness-in-the-Calderon-Problem-from-One-Boundary-Patch-September-24-2026), 24 September 2026.

**In plain words.** One puts voltages on a part of the surface of a body and measures the currents that flow out there. Can one find out from this what is inside? The body may conduct differently in different directions. Then one can always bend the inside without changing the measurements. This theorem says that for smooth bodies of dimension three or more this is the only
thing that remains unknown.

**Statement.** Let `M` be a compact connected smooth manifold of dimension `n >= 3` with nonempty smooth boundary, and let `P` be a nonempty open part of the boundary, not all of it. For a smooth Riemannian metric `g` on `M` and boundary values `f, h` with support in `P`, let `Q_g(f, h)` be the integral over `M` of the inner product of `du` and `dv`, where `u` and `v` are the harmonic functions with
boundary values `f` and `h`; harmonic, inner product and volume are those of `g`. For smooth `f` and `h` this is the integral over `P` of `h` times the outward normal derivative of `u`, which is the current that flows out. If `Q_g = Q_k` for two such metrics `g` and `k`, then there is a diffeomorphism `F` of `M`, smooth up to the boundary, that fixes every point of `P` and has `k = F^* g`.

If the measurements are made on the whole boundary, the same is true with an `F` that fixes the whole boundary (Corollary 1.2). For a bounded connected domain in `R^n` with smooth boundary and a smooth positive conductivity that is the same in all directions, the measurements on `P` determine the conductivity itself (Corollary 1.3).

**History, as told in the paper.** The problem is Calderon's. For conductivities that are the same in all directions and measurements on the whole boundary it was solved by Sylvester and Uhlmann. For real analytic metrics Lee and Uhlmann had it under additional hypotheses, and Lassas and Uhlmann without the topological ones among them and from one piece of the boundary. Guillarmou and Sa Barreto had it, also from one piece, for Einstein metrics with the same Einstein constant. For smooth metrics and measurements on the whole boundary there are results close to given metrics, in preprints of September 2026: by Lin close to the Euclidean metric, and by Munoz-Thon and Stefanov close to each conformally Euclidean metric. A preprint of Chen, Jiang, Liu and Tao of 2026 has results from one piece for quasianalytic metrics, and results for smooth metrics under additional hypotheses. For conductivities and partial data there are results of Bukhgeim and Uhlmann, of Kenig, Sjoestrand and Uhlmann, and of Isakov.

**What it gives us.** No page here depends on it yet. A later theorem of the same kind, for a metric together with a unitary connection of rank two, is in `metric-and-connection-from-one-boundary-patch`.

**Not said.** Dimension two is not treated, and metrics that are not smooth are not either. For conductivities some regularity is needed: a companion paper, OpenAI, [*Nonuniqueness for Bounded Measurable Scalar Conductivities in Three Dimensions*](https://github.com/openai/math/tree/main/preprints/Nonuniqueness-for-Bounded-Measurable-Scalar-Conductivities-in-Three-Dimensions-September-23-2026), 23 September 2026, states that two different bounded measurable conductivities on a ball in `R^3` can have the same measurements on the whole boundary. We have read only its abstract and the scope page. The theorem does not say how well the metric can be computed from inexact measurements.

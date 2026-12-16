---
rg: 2
id: ashkin-teller-currents-have-a-joint-limit
kind: claim
title: "On the critical line of the Ashkin-Teller model the height and all clusters of the primal and the dual current in a Jordan domain converge jointly to a Gaussian free field and two-valued sets of the same field (OpenAI)"
---

**ESTABLISHED (literature import)** by `ashkin-teller-currents-have-a-joint-limit-citation`. The result is OpenAI's, not ours.

**Parameters.** Let `J > 0` and `U <= J` with `sinh(2J) = e^(-2U)`. Put `t = (1 + e^(4U))^(-1/2)`, `g = (8/pi) arcsin(1/(2t))` and `a = (pi/2) sqrt(g)`. Then `4/3 < g <= 4`; for `U = 0` one has `g = 2`.

**The lattice model.** Let `D` be a bounded Jordan domain. For small `e > 0` let `P_e` be a simple polygon of nearest-neighbour edges of `e Z^2` such that, as `e` tends to 0, suitable parametrizations of `P_e` converge uniformly to one of the boundary of `D`, and every compact subset of `D` is finally inside `P_e`. Vertices are those of `e Z^2` on or inside `P_e`, dual vertices are the centres of the faces inside. Take signs `s` on the vertices and `s'` on the dual vertices with `s = 1` on `P_e` and, for every edge `uv` inside with dual edge `ff'`,

    (s(u) - s(v)) (s'(f) - s'(f')) = 0,

with probability proportional to `t` to the number of edges and dual edges whose ends have different signs. Given the signs, the edges of `P_e` are open. For all other pairs of an edge and its dual edge, independently: if `s'` differs at the ends of the dual edge, only the edge is open; if `s` differs at the ends of the edge, only the dual edge is open; otherwise only the edge is open with probability `1 - t`, only the dual edge with probability `1 - t`, and neither with probability `2t - 1`. Let `W_e` be the collection of the clusters of open edges, `F_e` that of the clusters of open dual edges, and `C_e` the cluster of `P_e`. The height `H_e` is 0 on `P_e`, and `H_e(f) - H_e(v) = (1/2) s(v) s'(f)` for a face `f` and a corner `v` of it. It is read as the distribution `e^2` times the sum of `H_e(v)` times the point mass at `v` over all vertices.

**The limit.** Let `h` be the Gaussian free field on `D`, zero on the boundary, with covariance `-log|z - w| + O(1)` near the diagonal. For such a field `f` let `A(x, y)(f)` be its two-valued set: a thin local set, containing the boundary, such that in every component of the complement `f` is a constant, `-x` or `y`, plus an independent field of the same kind. A procedure turns `f` into a collection of clusters: take `A(pi, pi)(f)`; in every component of its complement keep the cluster `A(pi, 2a - pi)` of the remaining field if the constant is `pi`, and `A(2a - pi, pi)` if it is `-pi`; then repeat with the remaining field in every component of the complement of a kept cluster. Let `F` be the collection for `f = h`. Let `W` consist of `A(a, a)(h)` and of the collections that the procedure gives for the remaining fields in all components of its complement.

**Theorem.** As `e` tends to 0,

    (H_e, W_e, F_e, C_e)   converges jointly in law to   (h/(pi sqrt(g)), W, F, A(a, a)(h)).

The height converges in `H^s_loc(D)` for every `s < -1` and `C_e` in the Hausdorff metric. For the collections convergence means: for every `r > 0`, in the end every cluster of diameter larger than `r` on either side is within Hausdorff distance `r` of a cluster on the other side.

**What it does not say.** The paper says that no claim is made about area measures of clusters, magnetization fields, all domain walls of the spins, or an exact exponent of the metric.

Source: OpenAI, *The joint scaling limit of critical Ashkin-Teller currents*, 6 October 2026, https://github.com/openai/math/tree/main/preprints/The-joint-scaling-limit-of-critical-Ashkin-Teller-currents-October-6-2026

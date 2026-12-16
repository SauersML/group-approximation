---
rg: 2
id: fk-planar-maps-converge-for-every-q
kind: claim
title: "Random planar maps with the critical random-cluster weight tend to a Liouville quantum sphere with CLE loops for 0 < q <= 4, and to the Brownian continuum random tree for q > 4 (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Canonical conformal limits of subcritical FK planar maps*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Canonical-conformal-limits-of-subcritical-FK-planar-maps-September-24-2026/main.pdf), 24 September 2026, Theorem 1.1.

**Statement.** Choose a rooted planar map with `n` edges together with a set of its edges, with probability proportional to `q^{ℓ/2}`, where `ℓ` is the number of loops that separate the clusters from the dual clusters. Let `n -> ∞` with `q > 0` fixed. The map has its graph distance and the probability measure proportional to the degree of the vertices.

- *`0 < q < 4`.* Let `γ` in `(√2, 2)` be given by `q = 2 + 2 cos(πγ^2/2)`, and let `κ = 16/γ^2`. Glue equilateral triangles along the map and make the resulting sphere the Riemann sphere, normalized by three random points. Then the area, the distances of all pairs of vertices times a suitable number `a_n -> 0`, and the nested loops converge jointly in law to those of the `γ`-Liouville quantum sphere of area one with an independent whole-plane nested CLE_κ.
- *`q = 4`.* The same holds with the critical Liouville sphere (`γ = 2`), which the paper constructs, and CLE_4: OpenAI, [*The critical Liouville quantum sphere and geometric limits of FK maps at q=4*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-critical-Liouville-quantum-sphere-and-geometric-limits-of-FK-maps-at-q-equals-4-September-24-2026/main.pdf), 24 September 2026, Theorem 1.2.
- *`q > 4`.* With distances times `c(q) n^{-1/2}`, for a constant `c(q) > 0`, the map with its degree measure converges to the Brownian continuum random tree, in law and in the Gromov--Hausdorff--Prokhorov topology: OpenAI, [*Brownian continuum random tree limits of finite Fortuin–Kasteleyn maps above four*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Brownian-continuum-random-tree-limits-of-finite-Fortuin-Kasteleyn-maps-above-four-September-24-2026/main.pdf), 24 September 2026, Theorem 1.1.

**As metric spaces, for `q < 4` and for spanning trees.** OpenAI, [*Metric-measure limits of subcritical FK and spanning-tree planar maps*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Metric-measure-limits-of-subcritical-FK-and-spanning-tree-planar-maps-September-24-2026/main.pdf), 24 September 2026, Theorem 1.1: for `0 < q < 4`, and also for uniform pairs of a map and a spanning tree (then `γ = √2`), the maps, with distance times a suitable number `a_n -> 0` and with the degree measure, converge in law in the Gromov--Hausdorff--Prokhorov topology to the `γ`-Liouville quantum sphere of area one. For `q = 4` the same is Corollary 1.3 of the paper on this case.

**The question it answers.** What large random planar maps with a random-cluster model look like. For `q < 4` this includes the finite spherical cases of the conjecture of Gwynne and Miller on graph distances (their Conjecture 1.7). For `q = 1`, where the map is uniform, the limit as a metric space was known before (Bettinelli, Jacob and Miermont, after Le Gall and Miermont; Miller and Sheffield for the quantum sphere). Limits of the encoding of the maps by words were known too (Sheffield; Gwynne, Mao and Sun; for `q = 4` Da Silva, Hu, Powell and Wong). For `q > 4` it is a prediction in the appendix of Sheffield's paper on the inventory model, which Feng stated again as a conjecture; Feng proved the version for an infinite map. For maps whose blocks are weighted by their number of edges only, Stufler proved limits of this kind ([arXiv:2608.21063](https://arxiv.org/abs/2608.21063), 2026).

**What it gives us.** No page of ours uses these theorems yet.

**What it leaves open.** The size of the factor `a_n` for `q <= 4`: the papers give no formula for it. The paper on metric limits also says that it does not treat every version of the conjecture of Gwynne and Miller.

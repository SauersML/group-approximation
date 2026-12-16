---
rg: 2
id: fk-interface-counts-tend-to-minkowski-content
kind: claim
title: "For 1 <= q < 4 the steps of the critical random-cluster interface in the unit square on the square lattice of mesh 1/n, each with mass c(q) n^(-d), converge jointly with the curve to the Minkowski content of its SLE limit of dimension d (OpenAI)"
distinct_from:
  random-cluster-interfaces-converge-to-sle: "That page is about the limit of the curve. This one adds the limit of the number and the places of its steps."
---

**ESTABLISHED (literature import)** by `fk-interface-counts-tend-to-minkowski-content-citation`. The result is OpenAI's, not ours.

**The model.** Let `1 <= q < 4` and

    p = sqrt(q)/(1 + sqrt(q)),     k = 4 pi/arccos(-sqrt(q)/2),     d = 1 + k/8.

Let `D = (0, 1)^2`, `a = (0, 0)`, `b = (1, 1)`. On the vertices of `n^(-1) Z^2` in the closed square take the random-cluster measure with edge weight `p` and cluster weight `q`, where all vertices on the left and the upper side are identified, the edges on these two sides are open, and the edges on the two other sides are random. The interface from `a` to `b` runs through midpoints of edges, between the cluster of the left and upper side and the dual cluster of the other two sides. Let `c_n` be this curve, with its ends joined to `a` and `b` and moved into the closed square by the nearest-point map, let `N_n` be the number of its steps, and for `c > 0` let `m_(n,c)` be the measure that gives mass `c n^(-d)` to the midpoint of each step (moved in the same way).

**The limit.** Let `C` be chordal `SLE_k` in `D` from `a` to `b`. Its content measure `m_C` is the limit in probability, as `r` tends to 0, of `r^(d-2)` times the area on the set of points of the plane at distance less than `r` from `C`, moved into the closed square by the nearest-point map.

**Theorem.** For every fixed `q` in `[1, 4)` there is a constant `c(q)` in `(0, infinity)` such that, as `n` tends to infinity,

    (c_n, m_(n,c(q)))   converges jointly in law to   (C, m_C),

for curves uniformly up to increasing reparametrization, for measures weakly. In particular `c(q) n^(-d) N_n` converges in law to the total mass of `m_C`.

**What it does not say.** The value of `c(q)` is not given, and the paper claims no uniformity as `q` tends to 4. The theorem is for the unit square with these marked points.

Source: OpenAI, *Natural Occupation Measures for Critical Square-Lattice FK Interfaces*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Natural-Occupation-Measures-for-Critical-Square-Lattice-FK-Interfaces-October-5-2026

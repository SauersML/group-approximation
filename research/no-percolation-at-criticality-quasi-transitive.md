---
rg: 2
id: no-percolation-at-criticality-quasi-transitive
kind: claim
title: "At the critical probability bond percolation on an infinite quasi-transitive graph has no infinite cluster, unless the critical probability is one (OpenAI)"
distinct_from:
  fpbs-critical-no-infinite-cluster: "that is the case of nonamenable graphs, known since 1999 and 2016; this is the statement for all quasi-transitive graphs, amenable ones included."
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*No percolation at criticality on quasi-transitive graphs*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/No-percolation-at-criticality-on-quasi-transitive-graphs-September-24-2026/paper.pdf), 24 September 2026, Theorem 1.1.

**Statement.** Let `G` be an infinite, connected, locally finite graph whose automorphism group has finitely many orbits on vertices, for example a Cayley graph of a finitely generated infinite group. Keep each edge independently with
probability `p`, and let `p_c` be the infimum of the `p` for which infinite clusters occur with positive probability. If `p_c < 1`, then for `p = p_c` almost surely all clusters are finite.

**The question it answers.** The criticality conjecture of Benjamini and Schramm for bond percolation. It was known for graphs of exponential growth (Hutchcroft) and for unimodular graphs whose return probabilities have a stretched exponential bound with exponent
above 1/2 (Hermon and Hutchcroft), which includes some groups of intermediate growth. For the lattices `Z^d` it was known for `d = 2` by planar methods and for `d >= 11` (Fitzner and van der Hofstad, after the lace expansion in high
dimension). For all `d >= 2` the paper names an earlier public announcement with a Lean formalization, by Justin Leder in August 2026; so the lattice case is not new here.

**What it gives us.** For every Cayley graph with `p_c < 1` independent coin flips on the edges at `p = p_c` cut the group into finite clusters, and the probability that a given vertex lies in an infinite cluster is a continuous function of `p` at `p_c`.
New are those groups of subexponential growth that the earlier theorems do not reach. For nonamenable groups, where always `p_c < 1`, see `fpbs-critical-no-infinite-cluster` and `fpbs-benjamini-schramm-universal`.

**What it leaves open.** Percolation on vertices instead of edges is not covered by this theorem.

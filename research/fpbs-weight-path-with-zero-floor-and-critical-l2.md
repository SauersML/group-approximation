---
rg: 2
id: fpbs-weight-path-with-zero-floor-and-critical-l2
kind: claim
title: "On F_5 x Z a path of edge weights can pass through weights with an unbounded two-point operator and still end at the critical point with a bounded one"
distinct_from:
  fpbs-weighted-surface-continuity-reduces-to-uniform-floor: "that says that a bounded two-point operator at the end of a path of weights is equivalent to a uniform bound along the whole path; this is a counterexample to it."
  fpbs-uniform-floor-equivalence-restricted-to-monotone-paths: "that is the repaired equivalence, for paths that stay below their end; the path here goes above its end."
---

**ESTABLISHED (2026-12-16)** by `fpbs-weight-path-with-zero-floor-and-critical-l2-proof`.

Let `Gamma = F_5 x Z` with its standard generating set `S` and Cayley graph `G`, the product of the tree with ten links at each place and a line. For weights `q in [0,1)^S` keep each edge of type `s` with probability `q_s`, let `T_q` be the operator of connection probabilities, and `φ(q) = 1/||T_q||`, with `φ(q) = 0` if `T_q` is
not bounded. Let `γ` be the path that goes straight from `0` to `(3/4) 1_S` and then straight back to `p_c 1_S`.

**Statement.** `φ(γ(0)) = 1` and `φ(γ(1)) >= 1/9`, but `φ = 0` at the weight `(3/4) 1_S`. So the end point has a bounded two-point operator, and `inf φ` along the path is `0`.

**What it decides.** Item 1 of `fpbs-weighted-surface-continuity-reduces-to-uniform-floor` says that the first is equivalent to `inf φ > 0`, for every continuous path in `[0,1-ε]^S` from a weight with `φ > 0` to the critical point. So that claim is false as it was stated. For paths that stay below their end point this is no
counterexample.

**Where it comes from.** Three referees of that claim gave such a path on `F_4 x Z` on 17 September 2026. The example here is the same with one more generator, because then the bound at the critical point is two lines.

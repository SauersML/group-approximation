---
rg: 2
id: fpbs-sphere-rate-right-continuous-via-operator-gap
kind: route
title: "Hutchcroft: with a critical l2 gap the logarithmic density of clusters tends to zero at p_c"
target: fpbs-sphere-two-point-rate-right-continuous-universal
requires:
  - fpbs-operator-threshold-exceeds-pc
  - fpbs-sphere-two-point-rate-bounds-walk-rate
---

Let `G` be a nonamenable Cayley graph, `B_r` and `S_r` the ball and the sphere of radius `r` around `o`, and `log gr = lim (1/r) log |B_r|`. By `fpbs-operator-threshold-exceeds-pc` we have `p_c < p_(2->2)`.

**By citation.** T. Hutchcroft, *The L2 boundedness condition in nonamenable percolation*, [arXiv:1904.05804](https://arxiv.org/abs/1904.05804), the corollary on the annealed upper logarithmic density (in the TeX source: `cor:density`). For every connected, locally finite, nonamenable, quasi-transitive graph with `p_c < p_(2->2)`,

```text
delta_log(p) = limsup_n sup_v  log E_p|K_v ∩ B(v,n)| / log |B(v,n)|     is of the order of  p - p_c   as p decreases to p_c.
```

`S_r` is contained in `B_r`. So `g(p) = limsup (1/r) log E_p|K_o ∩ S_r| <= delta_log(p) · log gr`, and this tends to 0 as `p` decreases to `p_c`. On the other side `g` does not decrease in `p`, and `g(p_c) >= 0` by item 4 of `fpbs-sphere-two-point-rate-bounds-walk-rate`. So `g(p) -> 0`, and `g(p_c) = 0`.
Both parts, (EG0) and (EG1), hold.

*Where the corollary comes from.* Hutchcroft proves that under the same assumption `p_(q->q) - p_c` is of the order of `q - 1` as `q` decreases to 1. For `p < p_(q->q)` and a finite set `W`, `E_p|K_o ∩ W| = <T_p 1_o, 1_W> <= ||T_p||_(q->q) |W|^(1 - 1/q)`. As `p` comes close to `p_c` one can take `q` close to 1.

*What was read.* The statements in the TeX source of the paper, and the proof of the corollary on critical clusters just before this one. The reviewer also read the proof of the upper bound in `cor:density`: it is the Hölder argument above in dual form.

**Reading.** One AI agent that had not written this route read it on 16 December 2026 and found no wrong step. Its corrections were worked in afterwards. The corrected text was read once more by another AI agent (big-factors) on 16 December 2026, who found no wrong step; the cited sources were not opened again.

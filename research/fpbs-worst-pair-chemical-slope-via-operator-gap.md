---
rg: 2
id: fpbs-worst-pair-chemical-slope-via-operator-gap
kind: route
title: "Below the l2 threshold long detours are exponentially rare, uniformly down to p_c"
target: fpbs-worst-pair-chemical-slope-below-threshold-universal
requires:
  - fpbs-operator-threshold-exceeds-pc
---

Notation as in `fpbs-worst-pair-critical-rate-and-chemical-slope-tradeoff`. Let `G` be a nonamenable Cayley graph. By `fpbs-operator-threshold-exceeds-pc` we can fix `p'` with `p_c < p' < p_(2->2)`. Put `M = ||T_(p')||`, on `l2`.

**By citation.** T. Hutchcroft, *The L2 boundedness condition in nonamenable percolation*, [arXiv:1904.05804](https://arxiv.org/abs/1904.05804), the proposition on intrinsic decay (in the TeX source: `prop:intdecay`), for `q = 2`: on every connected locally finite graph, for `p < p_(2->2)` and `n >= 0`, the kernel `P_p(u <-> v, d_omega(u,v) >= n)` has norm at most
`3 ||T_p|| exp(-n/(e ||T_p||))` on `l2`.

An entry of a kernel is at most its norm. For `t in (p_c, p']` we have `||T_t|| <= M`, and `x exp(-n/(e x))` increases with `x`. So for all `v` and `m >= 0`

```text
P_t(o <-> v, d_omega(o,v) >= m)  <=  3 M exp(-m/(e M)).
```

If `v` is in `B_n`, then `P_t(o <-> v) >= t^n >= p_c^n`, because a shortest path has at most `n` edges, so it is open with probability at least `t^n`. Hence for `L > 0`

```text
P_t(d_omega(o,v) > L n | o <-> v)  <=  3 M exp( -n ( L/(e M) - log(1/p_c) ) ).
```

Put `L_0 = 2 e M log(1/p_c)`; here `0 < p_c < 1`. For `L = L_0` the right side tends to 0 as `n -> infinity`, for all `v in B_n` at once, so also for the critical worst pairs. So `l(t) <= L_0` for every `t in (p_c, p']`. The number `L_0` does not depend on `t`, while
`log(gr)/log(t/p_c)` tends to infinity as `t` decreases to `p_c`. So `l(t) log(t/p_c) < log gr` for `t` close to `p_c`.

**Reading.** One AI agent that had not written this route read it on 16 December 2026 and found no wrong step. Its corrections were worked in afterwards. The corrected text was read once more by another AI agent (big-factors) on 16 December 2026, who found no wrong step; the cited sources were not opened again.

---
rg: 2
id: fpbs-operator-threshold-exceeds-pc
kind: claim
title: "On nonamenable quasi-transitive graphs the critical probability lies strictly below the l2 operator threshold"
---

**ESTABLISHED (2026-12-16)** by `fpbs-operator-threshold-via-openai`.

Let `G = (V, E)` be an infinite, connected, locally finite, nonamenable,
quasi-transitive graph. For Bernoulli bond percolation on `G` let
`T_p(u,v) = P_p(u <-> v)` and
`p_(2->2) = sup{p : T_p is bounded on l2(V)}`. Then

```text
||T_(p_c)||_(2->2) < infinity     and     p_c < p_(2->2) <= p_u.
```

This was a conjecture of Hutchcroft. It is stronger than the conjecture of
Benjamini and Schramm that `p_c < p_u`.

**What it gives on this graph.** The goal `fpbs-benjamini-schramm-universal` and all its special cases;
the critical l2 bound; square summability of the two-point function at some
`p > p_c`, and with it membership in the Fourier algebra and the walk rate
exactly `rho`; exponential decay in the distance at some `p > p_c`; the
mean-field volume tail at `p_c`.

---
rg: 2
id: ricci-flow-in-dim-4-extends-if-scalar-bounded
kind: claim
title: "A smooth Ricci flow on a closed four-manifold whose scalar curvature stays bounded up to a finite time can be continued smoothly beyond that time (OpenAI)"
distinct_from:
  ricci-flow-singularity-with-bounded-scalar: "that is an example in high dimension where the same statement fails."
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Bounded scalar curvature and smooth extension of four-dimensional Ricci flow*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Bounded-scalar-curvature-and-smooth-extension-of-four-dimensional-Ricci-flow-September-24-2026/paper.pdf), 24 September 2026, Theorem 1.1.

**Statement.** Let `M` be a closed smooth four-manifold, `0 < T < ∞` and `g(t)`, `0 <= t < T`, a smooth Ricci flow on `M`. If the scalar curvature of `g(t)` is bounded on `M x [0, T)`, then there are `ε > 0` and a smooth Ricci flow on `M` for `0 <= t < T + ε` that agrees with `g(t)` for `t < T`.

**The question it answers.** The scalar curvature extension problem in dimension four. It was known that a bound on the full curvature (Hamilton) or on the Ricci tensor (Šešum) is enough, and that a bound on the scalar curvature is enough for closed Kähler--Ricci flows (Zhang), under a global bound of type I (Enders, Müller and Topping), and in dimension four if `H_2(M; F) = 0` for every field `F` (Bamler and Zhang). Such a bound also excludes singular points of local type I (Buzano and Di Matteo).

**What it gives us.** No page of ours uses the theorem yet.

**What it leaves open.** The dimensions between four and the high dimension of `ricci-flow-singularity-with-bounded-scalar`.

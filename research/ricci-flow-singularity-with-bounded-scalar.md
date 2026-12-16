---
rg: 2
id: ricci-flow-singularity-with-bounded-scalar
kind: claim
title: "For some q >= 10 a smooth Ricci flow on S^2 x S^(q+1) has bounded scalar curvature up to a finite time at which its full curvature becomes infinite (OpenAI)"
distinct_from:
  ricci-flow-in-dim-4-extends-if-scalar-bounded: "that says that this cannot happen in dimension four."
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*A closed Ricci flow with bounded scalar curvature and finite-time curvature blowup*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-closed-Ricci-flow-with-bounded-scalar-curvature-and-finite-time-curvature-blowup-September-24-2026/paper.pdf), 24 September 2026, Theorem 1.1.

**Statement.** There are an integer `q >= 10`, a time `T > 0` and a smooth Ricci flow `g(t)`, `0 <= t < T`, on the closed manifold `S^2 x S^{q+1}`, such that the scalar curvature is bounded on the whole flow and the maximum of the norm of the full curvature tensor tends to infinity as `t -> T`. So `T` is the maximal time of existence.

**The question it answers.** Whether every singularity at a finite time of a Ricci flow on a closed manifold of dimension at least four has unbounded scalar curvature. The answer is no in this generality. The flow itself comes from a construction of Stolarski, who named bounded scalar curvature as a possible feature of his examples; new here is the proof of the bound.

**What it gives us.** No page of ours uses the theorem yet.

**What it leaves open.** Which dimensions have such flows. The example has a dimension `q + 3 >= 13`, and its products with flat tori give one in every larger dimension; dimension four is excluded by `ricci-flow-in-dim-4-extends-if-scalar-bounded`.

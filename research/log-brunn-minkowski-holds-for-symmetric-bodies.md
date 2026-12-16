---
rg: 2
id: log-brunn-minkowski-holds-for-symmetric-bodies
kind: claim
title: "The logarithmic Brunn--Minkowski inequality holds for all origin-symmetric convex bodies in every dimension (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*The logarithmic Brunn–Minkowski conjecture*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-logarithmic-Brunn-Minkowski-conjecture-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1 and Corollary 1.2.

**Statement.** Let `K` and `L` be convex bodies in `R^n`, `n >= 1`, with `K = -K` and `L = -L`, let `h_K` and `h_L` be their support functions, `h_K(u) = max {<x, u> : x in K}` for unit vectors `u`, and let `0 <= λ <= 1`. Then the convex body of all `x` with `<x, u> <= h_K(u)^{1-λ} h_L(u)^λ` for all unit vectors `u` has volume at least `|K|^{1-λ} |L|^λ`.

Corollary 1.2: the same with the mean `((1-λ) h_K^p + λ h_L^p)^{1/p}`, `0 < p < 1`, in place of the geometric mean, and the lower bound `(1-λ)|K|^{p/n} + λ|L|^{p/n}` for the volume to the power `p/n`.

**The question it answers.** A conjecture of Böröczky, Lutwak, Yang and Zhang, who proved it in the plane. It was known for several classes of bodies, among them bodies with the same `n` coordinate reflections as symmetries (Saroglou). The paper also notes that Stancu had announced the inequality in all dimensions, with details deferred.

**What it gives us.** As the paper notes, with a theorem of Saroglou it gives the (B)-conjecture: for a measure with density `e^{-V}`, `V` even and convex, and an origin-symmetric convex body `K` the function `t -> μ(e^t K)` is log-concave. No page of ours uses the theorem yet.

**What it leaves open.** Bodies that are not origin-symmetric are not treated.

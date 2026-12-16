---
rg: 2
id: op-ns-3d-forced-blowup
kind: claim
title: "For some smooth, rapidly decaying force and data the three-dimensional Navier-Stokes equations have no global smooth bounded-energy solution"
---
**Statement** (statement (C) of the Clay problem description, same source as [[op-ns-3d-smooth-global-regularity]]). For ν > 0 (the value does not matter, by scaling) there are a smooth divergence-free u° with |∂^a u°| ≤ C_{aK}(1+|x|)^{−K} and a smooth f with |∂_x^a∂_t^m f| ≤ C_{amK}(1+|x|+t)^{−K} for which u_t + (u·∇)u = νΔu − ∇p + f, div u = 0, u(·,0) = u° has no smooth solution on R³×[0,∞) with bounded energy.

**Status on 2026-12-15: announced with a formal proof reported by its authors, not refereed, not checked by us; without a route it counts as open in this graph.** A manuscript of 8 September 2026, https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf, claims more (Theorem 1.1): zero data and a force in C_c^∞(R³×(0,∞)), for every ν > 0. Its Corollary 10.6 is the torus version, statement (D) of the problem description; formal (Lean) code is reported at https://openai.com/index/navier-stokes-solution/. Lei and Ren, https://arxiv.org/abs/2611.41379 (preprint), give a simplified self-contained proof. The Clay Institute has a notice about the announcement that the problem "has apparently been settled" and calls its evaluation process deliberately unhurried (https://www.claymath.org/news/navier-stokes-announcement/). We found no refereed publication and did not check the proof or the code.

**What does not follow.** Nothing about the unforced problem. Constantin, Ignatova and Vicol, https://arxiv.org/abs/2609.20803 (preprint), argue that under the anisotropic bounds and the exact axisymmetry near the singular point of that construction an analytic force, in particular zero force, gives regularity.

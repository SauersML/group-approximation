---
rg: 2
id: generic-inextendibility-near-rotating-kerr
kind: claim
title: Near every rotating subextremal Kerr solution the smooth two-ended vacuum data whose maximal development has a future extension with continuous metric and locally square-integrable connection form a meagre set (OpenAI)
---

**ESTABLISHED (literature import)** by `generic-inextendibility-near-rotating-kerr-citation`. The result is OpenAI's, not ours.

This is a local form of strong cosmic censorship: near a fixed rotating Kerr solution, generic data have no future extension, of the regularity described below, beyond the part of spacetime that they determine. No symmetry is assumed.

**The data.** Fix `M > 0` and `a` with `0 < |a| < M`. Let `(h_0, K_0)` be the data of the Kerr solution with mass `M` and rotation `a` on the hypersurface `Sigma = R x S^2` through the bifurcation sphere, with both ends, and let `rho >= 1` be a smooth function that is the radial coordinate far out on each end. For pairs of
symmetric 2-tensors on `Sigma` put

`p_m(u, v) = sum over j <= m of ( sup rho^(1+j) |D^j u| + sup rho^(2+j) |D^j v| )`,

with the connection `D` and the norms of `h_0`. Let `X` be the set of all smooth pairs `d = (h, K)`, `h` a complete Riemannian metric, that solve the vacuum constraints `R(h) + (tr K)^2 - |K|^2 = 0` and `div K - d(tr K) = 0` and have all `p_m(d - (h_0, K_0))` finite, with the topology of all these seminorms. For `eps > 0` let `U_eps` be the set of `d` in `X` with `p_10(d - (h_0, K_0)) < eps`. Every `d` has a
maximal globally hyperbolic vacuum development `M_d`, unique up to isometry.

**The extensions.** A *future extension* of `M_d` is a smooth isometric embedding of `M_d`, preserving the time orientation, onto a proper open subset of a connected time-oriented smooth 4-manifold with a continuous Lorentz metric whose components lie in `W^(1,2)_loc`, such that some future-directed timelike `C^1` curve in it stays in the image of `M_d` until its end point, which is on the
boundary of the image. No field equation is asked for outside the image. For a continuous metric the condition `W^(1,2)_loc` means that the weak Christoffel symbols are locally square-integrable.

**Theorem.** For all `M` and `a` as above there is `eps > 0` such that the set of `d` in `U_eps` for which `M_d` has a future extension is meagre in `U_eps`, that is, a countable union of nowhere dense sets.

For extensions with a metric of class `C^1` or `C^2` this is contained in the theorem, because such a metric is continuous with components in `W^(1,2)_loc`. The other two papers prove these cases separately, for `0 < a < M` and each with its own `eps`.

**What it does not say.** The case `a = 0`, the extremal case and data far from Kerr are not covered, `eps` depends on `M` and `a`, and inextendibility is not said to be an open condition. Extensions with a metric that is only continuous are not excluded: Dafermos and Luk (2025) proved that the development of suitably controlled data given inside the black hole has a continuous extension across a part of the Cauchy horizon.

Source: OpenAI, *Generic Future Inextendibility with Square-Integrable Connection Near a Fixed Kerr Spacetime*, 23 September 2026, https://github.com/openai/math/tree/main/preprints/Generic-Future-Inextendibility-with-Square-Integrable-Connection-Near-a-Fixed-Kerr-Spacetime-September-23-2026

Source: OpenAI, *Generic C1 Future Inextendibility Near Rotating Subextremal Kerr Spacetimes*, 23 September 2026, https://github.com/openai/math/tree/main/preprints/Generic-C1-Future-Inextendibility-Near-Rotating-Subextremal-Kerr-Spacetimes-September-23-2026

Source: OpenAI, *Quantitative Near-Kerr Evolution and Generic C2 Future Inextendibility*, 23 September 2026, https://github.com/openai/math/tree/main/preprints/Quantitative-Near-Kerr-Evolution-and-Generic-C2-Future-Inextendibility-September-23-2026

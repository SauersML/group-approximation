---
rg: 2
id: thin-held-sets-never-lengthen-displacements
kind: claim
title: "For every alpha > -0.90616... a held set that has little capacity at every scale round a point never makes the elastic displacement at this point longer; so where elastic fields grow without bound, the held set is thick at arbitrarily small scales"
artifacts: []
distinct_from:
  held-bodies-shorten-far-displacements: "That page is about points far from one held body, of any shape. This one is about points with held parts at all distances, if each of these parts is small compared with its distance."
  elastic-fields-are-bounded-in-arbitrary-domains: "That page bounds elastic fields in all domains, for alpha from -0.85899... to 27.63347.... This one allows every alpha > -0.90616..., but only sets that are thin at every scale."
  what-can-decide-elastic-boundedness: "That page shows which methods can't settle the open values of alpha. This one settles them for thin sets, except at the end point -0.90616... itself."
---

**Status, 2026-12-18.** AI proof, AI review. One AI reader, started by the author and asked to look for an error, read both pages and finds the proof correct. The corrections to this page that the reader asked for are made. The search for earlier work is a first look only, see the end of the page. No human expert has read it, and nothing is formalized.

**What is known and what is added.** That elastic fields are bounded in arbitrary domains if `α` is near 0 comes from the work of V. Maz'ya and of G. Luo and V. Maz'ya, by weighted energy estimates. Whether it is so for all `α` is an open problem of Maz'ya; it is open for `-0.90616... <= α < -0.85899...` and for `α > 27.63347...`. This page doesn't close it. It treats all `α > -0.90616...` at once, for sets that are thin at every scale.

**In plain words.** Hold a set fixed inside elastic space and move everything far away by a vector `e`. Walk from far away towards a point `z`. On the way one passes the parts of the held set, first the distant ones, then the near ones. If each part is small compared with its distance from `z`, then each of them makes the displacement a little shorter, and they hardly disturb each other. So at `z` the displacement is at most as long as `e`, however many parts there are.

## Statement

`Lu = -Δu - α∇div u` in `R^3`, `α_0 = -(12-4√2)/7 = -0.90616...`. For a compact set `S` let `U_Se` be the elastic field that is 0 on `S` and tends to `e` at infinity. `cap` is the harmonic capacity, `4πr` for a ball of radius `r`.

1. *For every `α > α_0` there is an `ε > 0` such that: if `z` is not in `S` and `cap(S ∩ {2^k <= |x-z| <= 2^{k+1}}) <= ε2^k` for all integers `k`, then `|U_S(z)e| <= |e|` for every `e`.*
2. *For every `α > α_0` there are `ε > 0` and `C` such that: if `z` is not in `S` and this bound holds for all rings round `z` that are smaller than `R`, then every elastic field `u` in the ball `B_R(z)` that is 0 on `S` satisfies `|u(z)|^2 <= CR^{-3}∫_{B_R(z)}|u|^2`.*
3. *For `-1 < α < α_0` both are false for every `ε > 0`.*

Proof: `thin-held-sets-never-lengthen-displacements-proof`.

The sum of `2^{-k}cap(S ∩ {2^k <= |x-z| <= 2^{k+1}})` over all `k` may be as large as one likes. From the sizes of the changes alone, without their signs, one would only get a bound that depends on this sum.

## What it means for the open problem

For `α < α_0` the unbounded fields that we know are made with thin sets: a needle, and round a point near it a much smaller needle, and so on. Statement 1 says that above `α_0` nothing of this kind exists. By statement 2 a field can grow only on the way through scales at which the held set has a capacity of the size of the scale itself. There the parts of the set feel each other, and nothing here applies.

## Paths

1. *Thick scales, by a weight.* For `α -> ∞` the fields have divergence 0 and a pressure `q`. With the test field `u/|x-z|` the pressure stays in the formula, as `∫ q (x-z)·u/|x-z|^3`, and we have no bound for it. This way fails as it stands.
2. *Thick scales, by a test field of divergence 0.* With `θ = (x-z)/|x-z|` the field `-curl(θ×u)` has divergence 0, so the pressure drops out. But it isn't 0 on `S`. There it is the derivative of `u` along `θ`, and it leaves a term on `S` that has the good sign on the back and the bad sign on the side facing `z`. What bounds the front sides?
3. *One more ball.* Let `B` be a small ball round `z`. Then `|u(z)|` is bounded for all sets if and only if `C_{S∪B} <= C_S + K C_B` with one `K` for all `S` and `B`, where `C_S` is the matrix of forces. The capacity has this property with `K = 1`. Does the bound `C_S <= 4 cap S` help here?
4. *From thin to thick.* How large can `ε` be? For `α -> ∞` a value that can be calculated would say how thick an example has to be.

In numbers, by the reader: bodies made of balls, held in the mean over each ball. One needle on each of five scales, each placed so as to lengthen the vector as much as possible, leaves `|U_S(z)e|` at 0.932 for `α = 10^6`, 0.965 for `α = -0.85` and 0.975 for `α = -0.9`. For `α = -0.99` the same search gives 1.0145. This is no part of the proof.

## What was known

Boundedness and continuity near a boundary point for `α` near 0: G. Luo and V. Maz'ya, *Wiener type regularity of a boundary point for the 3D Lamé system*, Potential Anal. 32 (2010), 133-151 ([arXiv:0901.3186](https://arxiv.org/abs/0901.3186)). For pointwise bounds in arbitrary domains see also V. Maz'ya, [arXiv:1505.02339](https://arxiv.org/abs/1505.02339).

Fields round very many small bodies, with error bounds at every point: V. Maz'ya and A. Movchan, *Asymptotic treatment of perforated domains without homogenization* ([arXiv:0904.1792](https://arxiv.org/abs/0904.1792)), for the Laplacian; for an elastic body with small holes and displacement 0 on them, V. Maz'ya, A. Movchan and M. Nieves, *Mesoscale approximations for solutions of the Dirichlet problem in a perforated elastic body*, J. Math. Sci. 202 (2014), 215-244, of which we know the bibliographic record only. There the bodies have one size and a least distance. Here they may have all sizes and come arbitrarily near to the point, and the result is a bound for the length instead of an approximation.

Searched on 18 December 2026: the web, with two questions. We found no earlier statement of this kind. This is a first look and no finished search.

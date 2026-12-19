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

**A field can only grow without bound if the held set is thick at arbitrarily small scales.** This page shows it for every `α > -0.90616...`: at a point round which the held set is thin at every scale, the displacement is never longer than far away. Near a thick set the question is open for `α` between `-0.90616...` and `-0.85899...`. For all sufficiently large `α` there are thick sets near which fields are unbounded (`elastic-fields-are-unbounded-for-large-alpha`). If the set lies in a plane or a smooth surface or has a piecewise smooth boundary itself, fields are bounded, by the page `elastic-fields-stay-bounded-near-held-sets-in-surfaces` and by V. G. Maz'ya and B. A. Plamenevskii (1983). A material with positive energy has `α > 1/3`. So the lengthening by thin needles below `-0.90616...` belongs to no real material.

**Status, 2026-12-18.** AI proof, AI review. One AI reader, started by the author and asked to look for an error, read both pages and finds the proof correct. A second AI reader, who had no part in these pages, wrote a verdict before opening the first review and found no error. The corrections to this page that the readers asked for are made. Earlier work may exist, see the end of the page. No human expert has read it, and nothing is formalized.

**From where on it is new.** For `-0.194 < α < 1.524` statement 2 holds for every held set, thin or not, by the work of G. Luo and V. Maz'ya. For `α` between `-0.85899...` and `27.63347...` both statements hold for every held set, by the page `elastic-fields-are-bounded-in-arbitrary-domains`, which uses their method. So this page adds the values `-0.90616... < α < -0.85899...` and `α > 27.63347...`. In all domains, a question of Maz'ya, fields are not bounded for sufficiently large `α` (`elastic-fields-are-unbounded-for-large-alpha`); for the values next to the known range it is open. This page settles the sets that are thin at every scale.

**In plain words.** Hold a set fixed inside elastic space and move everything far away by a vector `e`. Walk from far away towards a point `z`. On the way one passes the parts of the held set, first the distant ones, then the near ones. If each part is small compared with its distance from `z`, then each of them makes the displacement a little shorter, and they hardly disturb each other. So at `z` the displacement is at most as long as `e`, however many parts there are.

## Statement

`Lu = -Δu - α∇div u` in `R^3`, `α_0 = -(12-4√2)/7 = -0.90616...`. For a compact set `S` let `U_Se` be the elastic field that is 0 on `S` and tends to `e` at infinity. `cap` is the harmonic capacity, `4πr` for a ball of radius `r`.

1. *For every `α > α_0` there is an `ε > 0` such that: if `z` is not in `S` and `cap(S ∩ {2^k <= |x-z| <= 2^{k+1}}) <= ε2^k` for all integers `k`, then `|U_S(z)e| <= |e|` for every `e`.*
2. *For every `α > α_0` there are `ε > 0` and `C` such that: if `z` is not in `S` and this bound holds for all rings round `z` that are smaller than `R`, then every elastic field `u` in the ball `B_R(z)` that is 0 on `S` satisfies `|u(z)|^2 <= CR^{-3}∫_{B_R(z)}|u|^2`.*
3. *For `-1 < α < α_0` both are false for every `ε > 0`.*

`ε` depends on `α`. Nothing is shown for its size as `α -> ∞`, so the theorem isn't uniform for nearly incompressible materials, and the incompressible limit itself isn't covered. `α = α_0` is open here.

Proof: `thin-held-sets-never-lengthen-displacements-proof`.

The sum of `2^{-k}cap(S ∩ {2^k <= |x-z| <= 2^{k+1}})` over all `k` may be as large as one likes. From the sizes of the changes alone, without their signs, one would only get a bound that depends on this sum.

## What it means for the open problem

For `α < α_0` the unbounded fields that we know are made with thin sets: a needle, and round a point near it a much smaller needle, and so on. Statement 1 says that above `α_0` nothing of this kind exists. By statement 2 a field can grow only on the way through scales at which the held set has a capacity of the size of the scale itself. There the parts of the set feel each other, and nothing here applies.

## Paths

1. *Thick scales, by a weight.* For `α -> ∞` the fields have divergence 0 and a pressure `q`. With the test field `u/|x-z|` the pressure stays in the formula, as `∫ q (x-z)·u/|x-z|^3`, and we have no bound for it. This way fails as it stands.
2. *Thick scales, by a test field of divergence 0.* With `θ = (x-z)/|x-z|` the field `-curl(θ×u)` has divergence 0, so the pressure drops out. But it isn't 0 on `S`. There it is the derivative of `u` along `θ`, and it leaves a term on `S` that has the good sign on the back and the bad sign on the side facing `z`. What bounds the front sides?
3. *One more ball.* Let `B` be a small ball round `z`. Then `|u(z)|` is bounded for all sets if and only if `C_{S∪B} <= C_S + K C_B` with one `K` for all `S` and `B`, where `C_S` is the matrix of forces. The capacity has this property with `K = 1`. Does the bound `C_S <= 4 cap S` help here?
4. *From thin to thick.* How large can `ε` be? For `α -> ∞` a value that can be calculated would say how thick an example has to be.

In numbers, by the first reader: bodies made of balls, held in the mean over each ball. One needle on each of five scales, each placed by a random search so as to lengthen the vector as much as it could, leaves `|U_S(z)e|` at 0.932 for `α = 10^6`, 0.965 for `α = -0.85` and 0.976 for `α = -0.9`. For `α = -0.99` the same search gives 1.017. This is no part of the proof.

## What was known

Boundedness and continuity near a boundary point for `α` near 0: G. Luo and V. Maz'ya, *Wiener type regularity of a boundary point for the 3D Lamé system*, Potential Anal. 32 (2010), 133-151 ([arXiv:0901.3186](https://arxiv.org/abs/0901.3186)). Statement 2 for these `α`, without "thin", is in V. Maz'ya's survey, Mem. Differ. Equ. Math. Phys. 64 (2015), (4.2.11) with Lemma 4.3.1. For pointwise bounds in arbitrary domains see also G. Luo and V. Maz'ya, *Pointwise inequalities for elliptic boundary value problems*, [arXiv:1505.02339](https://arxiv.org/abs/1505.02339).

For one thin cone and every `α > -1`, V. Maz'ya, S. Nazarov and B. Plamenevskii, Mat. Sb. 122(164) (1983), 435-457 = Math. USSR-Sb. 50 (1985), 415-437, Theorem 4.1, bound the field by a constant times its boundary values. A cone that is thin enough, with its tip at `z` and cut off close to it, satisfies the condition of statement 1. This holds below `α_0` too and doesn't contradict statement 3: there the needles stand beside `z`.

*Domains with a piecewise smooth boundary.* For every `α >= 0` and every bounded domain whose boundary is piecewise smooth and has no cusps, the field is at most a constant times the maximum of its boundary values: V. G. Maz'ya and B. A. Plamenevskii, *The first boundary value problem for classical equations of mathematical physics in domains with piecewise smooth boundaries*, I and II (in Russian), Z. Anal. Anwendungen 2 (1983), 335-359 and 523-551 ([doi:10.4171/zaa/71](https://doi.org/10.4171/zaa/71), [doi:10.4171/zaa/83](https://doi.org/10.4171/zaa/83)), p. 550 of part II. So for such domains nearly incompressible materials are settled too. The constant depends on the domain.

That the constant 1 fails for general boundary values, even in a ball, was shown by G. Pólya, Z. Angew. Math. Mech. 10 (1930), 353-360. For domains with smooth boundary G. Fichera, Arch. Rational Mech. Anal. 7 (1961), 373-387, proved a bound with a constant that depends on the domain. We know both from G. Kresin and V. Maz'ya, [arXiv:2009.01805](https://arxiv.org/abs/2009.01805).

Fields round very many small bodies, with error bounds at every point: V. Maz'ya and A. Movchan, *Asymptotic treatment of perforated domains without homogenization* ([arXiv:0904.1792](https://arxiv.org/abs/0904.1792)), for the Laplacian; for an elastic body with small holes and displacement 0 on them, V. Maz'ya, A. Movchan and M. Nieves, *Mesoscale approximations for solutions of the Dirichlet problem in a perforated elastic body*, J. Math. Sci. 202 (2014), 215-244, of which we know the bibliographic record only. There the bodies have one size and a least distance. Here they may have all sizes and come arbitrarily near to the point, and the result is a bound for the length instead of an approximation.

Searched on 17 and 18 December 2026: the web, zbMATH, arXiv, DataCite, OpenCitations and Hexagon. We found no earlier statement of this kind. On 18 December 2026 we also searched OpenAlex and MathOverflow and found nothing either. Earlier work may exist.

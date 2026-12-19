---
rg: 2
id: what-can-decide-elastic-boundedness
kind: claim
title: "What can decide for which alpha solutions of the Lamé system are bounded in all domains: outside -0.85899... to 27.63347... no other scale-invariant local test field works, and among negative alpha a held body seen from far can amplify exactly for alpha < -0.90616..."
artifacts: []
distinct_from:
  elastic-fields-are-bounded-in-arbitrary-domains: "That page proves boundedness for -0.85899... < alpha < 27.63347.... This one shows why its method ends there."
  held-bodies-shorten-far-displacements: "That page has the second statement for all alpha >= -0.90616..., with no upper limit, by another field."
  unbounded-elastic-fields-for-alpha-near-minus-one: "That page gives unbounded solutions for alpha < -0.90616.... This one shows that its first step, one small body, works for no larger negative alpha."
---

**Status, 2026-12-18.** AI proof, AI review. One AI reader, asked by the author to look for an error, read the proof and finds it correct; the closed interval in statement 2 and the second sentence of statement 1 are that reader's. A second AI reader, started by the author, read the whole proof and finds it correct; the repairs to statement 1 and the proof of its last sentence are that reader's. The points under "What was tried" are calculations or sketches and no proofs, except where it says so. No human expert has read it, and nothing is formalized.

**What is theirs and what is added.** For weights `Ψ(x)u`, with `Ψ` smooth and homogeneous of degree `2-n` (here -1), statement 1 rests on a theorem of G. Luo and V. Maz'ya (2007), for all elliptic systems of second order, as they describe it in arXiv:0901.3186: `Ψ` has to be the fundamental matrix `Φ` times a constant positive semidefinite matrix. That `Φ(x)u` itself fails for `α < -0.902` and for `α > 39.450` was shown by them in 2010; the exact range is from `elastic-fields-are-bounded-in-arbitrary-domains`. Added in statement 1 are test fields that aren't linear in `u`, and weights made for one given domain, also with a pole that is spread out. For statement 2 we found nothing in print; one of the bounds it rests on is known in the incompressible limit, see the end of the page.

**In plain words.** For which values of the parameter `α` do elastic fields stay bounded, whatever the shape of the surface along which the body is held? Two pages answer this for a part of the values. A third page shows that for all sufficiently large `α`, from some `α_1` on, they don't (`elastic-fields-are-unbounded-for-large-alpha`). Two ranges are left: a short one, `-0.90616... <= α < -0.85899...`, which belongs to no real material, and `27.63347... < α < α_1`. This page says which of the known ways can't settle them, and what was tried.

## Statement

`Lu = -Δu - α∇div u` in `R^3`, `α > -1`.

1. *Outside `[-0.8589..., 27.6334...]` there is no test field `V(x,u)`, homogeneous of degree -1 in `x`, zero where `u` is zero, continuously differentiable in `u` and independent of `Du`, for which `∫ Lu·V(x,u) dx` controls `|u(0)|`. Nor does a weight `P(x)u` made for one given domain, with `LP = δ_p` there, control `|u(p)|`. Let the domain be all of space outside a held set that lies in a ball. Then it doesn't help either to spread the pole out over a set outside this ball: if `ρ >= 0` is smooth with integral 1 and compact support there, no `P` with `LP = ρ1` and `P -> 0` at infinity gives an integral that is never negative.* So the way of Maz'ya and of Luo and Maz'ya, with any weight of this kind, linear in `u` or not, ends where it ends with the fundamental matrix.
2. *For `-0.90616... <= α <= 35.711...` every compact set of positive capacity that is held fixed in elastic space displaced by `e` makes the displacement shorter than `|e|` at all distant points. For `-1 < α < -0.90616...` a thin needle doesn't.* The reason is a bound for the force `C_S e` on the held set: for `α < 0` the eigenvalues of `C_S` differ by less than the factor `κ = (α+2)/(2α+2)`, and thin needles come as close to this factor as we like. The upper limit 35.711... comes from this proof only: by `held-bodies-shorten-far-displacements` the first sentence holds for every `α >= -0.90616...`.

Proof: `what-can-decide-elastic-boundedness-proof`.

## What is open

| `α` | bounded in all domains? |
|---|---|
| `-1 < α < -0.90616...` | no: `unbounded-elastic-fields-for-alpha-near-minus-one` |
| `-0.90616... <= α < -0.85899...` | open |
| `-0.85899... <= α <= 27.63347...` | yes: `elastic-fields-are-bounded-in-arbitrary-domains` |
| `27.63347... < α < α_1` | open for all domains |
| `α >= α_1` | no: `elastic-fields-are-unbounded-for-large-alpha` |
| every `α > 27.63347...`, tame boundaries | yes if the boundary is piecewise smooth (V. G. Maz'ya and B. A. Plamenevskii, 1983), and for a smooth domain without a compact subset of a smooth surface: `elastic-fields-stay-bounded-near-held-sets-in-surfaces` |

By `unbounded-elastic-fields-for-alpha-near-minus-one`, Theorem 1 of its proof, boundedness for one `α` would imply `|u| <= |e|` for every held body at every point, and one body and one point with `|u| > |e|` would refute it.

Earlier versions of this page guessed that the answer is yes for every `α > -0.90616...`. For large `α` that is wrong, by `elastic-fields-are-unbounded-for-large-alpha`.

## What was tried and didn't decide it

Calculated, not proved, unless it says otherwise.

1. *Dust with small capacity in every scale, turned from scale to scale.* At first order it amplifies only if one small body does. By statement 2 this is excluded for `-0.90616... <= α <= 35.711...`, and by `held-bodies-shorten-far-displacements` for all larger `α`. Near the incompressible limit the eigenvalues of `C_S` would have to differ by a factor of about 34. For a disc it is `(3α+4)/(2α+4) < 3/2`, for a thin needle about `(2α+2)/(α+2) < 2`, and for no body more than 4.
2. *Many weak needles round one point, at `α = -0.90616...` itself.* There the first order can be made zero, so the second order decides whether amplification goes on a little above this value. The second order is a quadratic form in the density of the needles, invariant under scaling and under rotation about `e`. Its symbol, a 2x2 matrix for each frequency, was calculated on a grid up to frequency 90: it is negative throughout, and at high frequencies it follows the local symbol, which is negative too. A cloud of 300 scatterers, solved directly, gives the same second order as the formula (-0.2123 and -0.2126). So such clouds shorten `e`.
3. *Cones.* They are harmless for every `α > 0` (Dindoš and Maz'ya), and for every `α > -1` if the cone is thin (Maz'ya, Nazarov and Plamenevskii) or a graph (Kozlov and Maz'ya in a paper of 1988, which we know only from their own quotation in Mat. Sb. 182 (1991), p. 638). For other cones and `α < 0` we have only numbers: for `α = -0.99, -0.96, -0.92, -0.88, -0.8` and a grid of exponents `λ` with `-1/2 <= Re λ < 0` there is a multiplier that excludes `r^λU(θ)` in every cone.
4. *Search for an amplifying body at `α = 10^6`:* 2 to 14 small held balls at distances from 0.5 to 3. The search pushed the balls away from the point, and `|u|` stayed below `|e|`. It could not see large connected bodies. A second search took 1, 3 or 6 rings of 16 touching balls with a common axis through the point, so discs with holes, tubes and shells, for `α = -0.88, 40, 1000`: `|u|` was at most `1 - 0.24h`, `1 - 0.71h` and `1 - 0.70h`, where `h` is the harmonic potential of the same body at the point. This is weak evidence: for `α = -0.98`, where a tilted needle amplifies, the second search finds nothing either, because these bodies are too symmetric. For each `α` the best body of all was one small ring far away, so the search ended at the case of one small body seen from far.
5. *A quadratic quantity with a weight that depends on the scale.* On a cone each exponent can have its own weight, because `u = 0` on the cone survives it. For a general set such a weight is an operator in `log r` and moves the zeros of `u`. This leaves the weights of statement 1.
6. *A weight made for the domain, with a pole that is spread out* over a ball round `p` about as large as the distance `d` to the held set, where `d` is small against the size of the domain: `LP = ρ1`. To give a bound that doesn't depend on the domain it needs `|P(x)| <= C/|x-p|` with one `C` for all domains. Let the domains grow; then `P -> 0` at infinity in the limit, and by statement 1 this fails (proved) if a ball separates the held set from the pole. The reason: the held set takes less than the whole pole, so far away the mean of `P` over rotations is a positive multiple of `Φ`. Without a bound on `P` nothing is excluded: with `P = Φ*ρ + K·1` and a large number `K` the integral is never negative.
7. *A bound for the force for `α > 35.711...`.* To extend statement 2 to all large `α` it is enough that the eigenvalues of `C_S` differ by a factor clearly below 34, for every `S`. This is solved, with the factor 4, in `held-bodies-shorten-far-displacements`. These ways didn't lead there:
   - *Averaging the force over rotations about `e`.* This lowers the energy, but the averaged force lives on the rotated set, and its capacity can be larger by any factor: a thin needle across `e` becomes a disc.
   - *The bounds for slow drag* that we know (see the end of the page) bound `C_S` from below, not from above.
   - *The equilibrium charge `μ` of `S` as a test.* In the limit it gives `e·C_Se = 2|e|^2 cap S - W`, `W = ∫F·Me`, where `F` is the force and `M(y) = ∫θθ^T dμ(x)/(4π|x-y|)`, `θ` the direction from `x` to `y`, `μ` with total mass `cap S`. `M` is positive, but `F·Me` can have either sign. For `|e| = 1` also `W = cap S + ∫q ∂_e h`, with the pressure `q` of the field and the harmonic potential `h` of `S`. So the question is how negative `∫q ∂_e h` can be.
   - *Correcting the harmonic potential.* `he` equals `e` on `S`, but its divergence isn't 0. It has to be corrected by a field that vanishes on `S`. The general bound for the equation `div v = g` has a constant that depends on the shape, and it is large if `S` encloses rooms with narrow openings. For the right side `g = -∂_e h` that is needed here a bound follows from `held-bodies-shorten-far-displacements`, but it comes from another field and not from a correction of `he`.
   As far as we see, all of them stop at the same place: near a set of arbitrary shape we can't control the pressure-like part `α div u` by the energy. The field that works has divergence 0 from the start.

Nos. 1, 2 and 4 have in common that they concern bodies that are small against their distance from the point, or weak. For one such body statement 2 is the answer, for many weak ones there is only the calculation in no. 2. For large `α` there is an example, `elastic-fields-are-unbounded-for-large-alpha`: a large body with a net of channels, or the same body with the channels closed. None of the searches above could have seen it.

## Paths

1. *A quantity that isn't local in `u`.* The force on the held set enters every energy identity; it has to drop out. `0 <= G_Ω <= Φ` as operators holds for every `α > -1` and bounds means over balls. Only the step from means to points near the boundary is missing.
2. *Growth of the set.* Does `|U_S(p)e|` always fall when `S` grows? If `S` is empty at first and a small body is added, `held-bodies-shorten-far-displacements` says yes for `α >= -0.90616...`.
3. *Large bodies by computer,* without an axis of symmetry through the point: two crossed plates with holes and slits of any kind, and dense sets of small pieces that don't lie in a surface, for large `α` and for `α` between -0.90616... and -0.85899...; in the second range also tilted plates and half shells. For `α >= -0.86` single plates and shells are settled: fields are bounded near every compact subset of a plane or a smooth surface, by the page `elastic-fields-stay-bounded-near-held-sets-in-surfaces`.
4. *Compactness.* If the bound fails for some `α`, is there a limit set with a bounded field that doesn't decay from scale to scale? Excluding this would settle the range.
5. *A weight that knows the domain, for held sets that are large in every scale.* If the held set takes up a fixed share, in capacity, of every ball round `p` from some size on, no. 6 above excludes nothing.
6. *A field to compare with.* On the page `held-bodies-shorten-far-displacements` there is a field without divergence that is 0 on the held set, tends to `e` and is nowhere longer than `e`. Can the elastic field be compared with it at a given point? The formula of Alt, Caffarelli and Friedman, which gives its bound, has the weight `1/|x-z|` that an estimate at the point `z` needs.

## What was known

The weights: V. Maz'ya for higher order equations, and G. Luo and V. Maz'ya, *Wiener type regularity of a boundary point for the 3D Lamé system*, Potential Anal. 32 (2010), 133-151 ([arXiv:0901.3186](https://arxiv.org/abs/0901.3186)), who use `Φ(x)u` for `-0.194 < α < 1.524` and show that it fails for `α < -0.902` and for `α > 39.450`. On p. 1 they quote their paper *Weighted positivity of second order elliptic systems*, Potential Anal. 27 (2007), 251-270: for weights that are smooth and homogeneous of order `2-n`, `L` is positive definite in the weighted sense "only if the weight is the fundamental matrix of L, possibly multiplied by a semi-positive definite constant matrix". Of the paper of 2007 itself we have read the abstract only. Cones: M. Dindoš and V. Maz'ya, [arXiv:1007.5495](https://arxiv.org/abs/1007.5495), Theorem 2.1; V. Maz'ya, S. Nazarov and B. Plamenevskii, Mat. Sb. 122(164) (1983), 435-457; V. Kozlov and V. Maz'ya, Mat. Sb. 182 (1991), 638-660. 

*Domains with a piecewise smooth boundary.* For every `α >= 0` and every bounded domain whose boundary is piecewise smooth and has no cusps, the field is at most a constant times the maximum of its boundary values: V. G. Maz'ya and B. A. Plamenevskii, *The first boundary value problem for classical equations of mathematical physics in domains with piecewise smooth boundaries*, I and II (in Russian), Z. Anal. Anwendungen 2 (1983), 335-359 and 523-551 ([doi:10.4171/zaa/71](https://doi.org/10.4171/zaa/71), [doi:10.4171/zaa/83](https://doi.org/10.4171/zaa/83)), p. 550 of part II. So for such domains nearly incompressible materials are settled too. The constant depends on the domain.

Force and capacity: J. Bławzdziewicz, E. Wajnryb, J. Given and J. Hubbard, *Sharp scalar and tensor bounds on the hydrodynamic friction and mobility of arbitrarily shaped bodies in Stokes flow*, Phys. Fluids 17 (2005), 033602, use the charge of a conductor as trial force, as the Lemma of the proof does. In our letters their bound is `C_S^{-1} <= 1/cap S` in the limit `α -> ∞`; we know it from their conference abstract. They also bound the trace. For every `α > -1` the same trial force gives `tr C_S^{-1} <= ((2α+3)/(α+1))/cap S`, with equality for a ball. For finite `α` we found neither these bounds nor the factor `κ`.

Searched on 17 December 2026: the web, zbMATH, OpenCitations, DataCite and arXiv's own search. We found nothing on `|u| < |e|` far from a held body. On 18 December 2026 we also searched OpenAlex and MathOverflow and found nothing either.

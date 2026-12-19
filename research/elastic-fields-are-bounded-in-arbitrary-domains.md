---
rg: 2
id: elastic-fields-are-bounded-in-arbitrary-domains
kind: claim
title: "Solutions of the Lamé system in an arbitrary open set of R^3, zero on the boundary, are bounded by a constant that doesn't depend on the set, for -0.85899... < alpha < 27.63347..., which includes every Poisson ratio from -1 to 0.4819: for alpha >= 0, sup|u| <= (1/(2 pi)) sup_y int |Lu(x)|/|x-y| dx"
artifacts: []
---

**Status, 2026-12-17.** AI proof, AI review. One AI reader, started by the author and asked to look for an error, read the proof line by line through all its versions and finds it correct. A second AI reader calculated the quadratic form of Section 1 and the exact range of Section 2 independently, before looking at the text, and checked Section 4(f); of the rest that reader has seen an older version only, and found it correct. No human expert has read it, and nothing is formalized.

**What is theirs and what is added.** The method is G. Luo and V. Maz'ya's: test the system with its fundamental matrix times the solution, and conclude from a positive integral that solutions are bounded in every bounded domain, with a constant that doesn't depend on it ([arXiv:0901.3186](https://arxiv.org/abs/0901.3186), [arXiv:1505.02339](https://arxiv.org/abs/1505.02339)). They do this for `-0.194 < α < 1.524`. Added here is one more integration by parts, after which the integral is a quadratic form in the gradient alone. This gives the exact range in which the inequality behind the method holds, `-0.85899... <= α <= 27.63347...`. For cones, boundedness was known for every `ν <= 1/2` (M. Dindoš and V. Maz'ya, [arXiv:1007.5495](https://arxiv.org/abs/1007.5495); in dimension 3 V. Maz'ya and B. Plamenevskii), with a constant that depends on the cone.

**In plain words.** Hold an elastic body fixed along its surface and push it inside. Is the displacement bounded by the force alone, however rough the surface is, with cusps, needles or fractal dust? For one scalar equation, as for an electric potential, the answer is yes by the maximum principle. Elasticity has three coupled components and no maximum principle. Here the answer is yes for every isotropic material that isn't nearly incompressible, and the constant doesn't depend on the shape.

## Statement

`Lu = -Δu - α ∇ div u` in an open set `Ω` of `R^3`, `α = 1/(1-2ν) > -1`, `ν` Poisson's ratio. `Ω` is arbitrary, bounded or not. `H(Ω)` is the closure of the smooth fields with compact support in `Ω` for the norm `|Du|_2`; it contains `W_0^{1,2}(Ω)`. Let `α_* = -0.85899...` and `α^* = 27.63347...` be the two solutions in `(-1,∞)` of

`α^4 = 24α^3 + 96α^2 + 120α + 48`.

**Theorem.** *Let `α_* < α < α^*`. The constants `C` below depend on `α` only.*

1. *If `u` is in `H(Ω)` and `Lu` in `L^{6/5}(Ω)`, then* `sup|u| <= 2c_α sup_y ∫ |Lu(x)|/|x-y| dx`, *where `c_α = 1/(4π)` for `α >= 0` and `c_α = (α+2)/(8π(α+1))` for `α < 0`. So the constant is `1/(2π)` for all `α >= 0` in the range.*
2. *Let `1 < q < 3` and `p = q/(q-1)`. If `u` is in `H(Ω)`, `Lu` in `L^p(Ω)` and `Du` in `L^q(Ω)`, then* `sup|u|^2 <= 2c_α (q/(3-q)) |Lu|_p |Du|_q`.
3. *Green's matrix satisfies `|G(x,y)| <= C/|x-y|` for all `x != y` in `Ω`, up to the boundary.*
4. *If `Lu = 0` in `Ω ∩ B_2h` and `u = 0` on `∂Ω ∩ B_2h`, then `sup_{B_h}|u|` is at most `C` times the mean of `|u|` over `B_2h`.*
5. *A boundary point where Wiener's integral diverges, `∫_0^1 cap(B̄_ρ \ Ω) ρ^{-2} dρ = ∞`, is regular: for smooth forces with compact support in `Ω` the solution tends to 0 there.*
6. *If a compact set of any shape in infinite elastic space is held fixed and the space is displaced by the vector `e` at infinity, then `|u| <= |e|` everywhere. Here the constant is 1.*

*All six follow from one inequality for smooth `u` with compact support in `R^3`: `∫ Lu·Φ_y u dx >= |u(y)|^2/2`, with the fundamental matrix `Φ_y`. It holds if and only if `α_* <= α <= α^*`.*

Proof: `elastic-fields-are-bounded-in-arbitrary-domains-proof`.

## Why it is true

Multiply the equation by `Φ_y u`. This product vanishes on the boundary because `u` does, so the shape of the boundary never enters. All terms that contain `u` without a derivative can be turned into 2x2 minors of `Du`, and what is left is `|u(y)|^2/2` plus one quadratic form in `Du` with weight `1/|x-y|`. The form is invariant under rotations and dilations. Spherical harmonics split it into 2x2 matrices, and the worst one belongs to degree 1. The sign of its determinant is the condition above.

## The printed question

V. Maz'ya, *Seventy Five (Thousand) Unsolved Problems in Analysis and Partial Differential Equations*, Integral Equations Operator Theory 90 (2018), article 25 ([doi:10.1007/s00020-018-2460-8](https://doi.org/10.1007/s00020-018-2460-8)), p. 23, states the inequality

`|u|_∞ <= C |Lu|_p^{1/2} |∇u|_q^{1/2}`, `1 < q < 3`, `p = q/(q-1)`    (5.17)

under the assumption `-0.194 < α < 1.524` (5.16), and continues: "Problem 42. Does (5.17) hold for an arbitrary domain Ω ⊂ R^3 without the assumption (5.16)?"

Problem 42 asks whether (5.17) holds without (5.16). For `α_* <= α <= α^*` it does (the end points by the last line of Section 4 of the proof), for `1 < q < 3` and every `u` in `W_0^{1,2}(Ω)` with `Lu` in `L^p` and `∇u` in `L^q`; `C` depends on `α` and `q`. The text before the problem calls `C` a constant that depends only on `α`. In that sense, with one constant for all `q < 3`, the inequality holds for no `α` at all: smoothed versions of `log(1 + log(1/|x|))e`, cut off near the unit sphere, have bounded norms on the right side for `q = 3`, `p = 3/2`, but aren't bounded together. So we read the question with a constant that may depend on `q` too, and in this sense the answer is yes here. For `-1 < α < -0.90616...` it doesn't hold, by `unbounded-elastic-fields-for-alpha-near-minus-one`. For all sufficiently large `α` it doesn't either, by `elastic-fields-are-unbounded-for-large-alpha`. For the other `α` the question stays open.

For bounded `Ω` and `2 <= q < 3` this is the whole class `W_0^{1,q}(Ω)`. For `q < 2` we assume `u` in `W_0^{1,2}(Ω)`, because for `u` that is only in `W_0^{1,q}(Ω)` the inequality fails even for the Laplacian; the proof page has an example.

Luo and Maz'ya (2015) call it an important open problem of linear elasticity whether solutions are uniformly bounded in arbitrary domains.

## What was known

- G. Luo and V. Maz'ya, *arXiv:0901.3186* (Potential Anal. 32 (2010)): the inequality with the weight `Φ` for `-0.194 < α < 1.524`; it fails for `α < -0.902` and for `α > 39.450`; and property 5 as a consequence of the inequality (their Theorem 1.5). In *arXiv:1505.02339* (J. Math. Sci. 210 (2015)) they derive property 2 for bounded domains from it, for `α >= 0` with the same constant. In an earlier paper (Potential Anal. 27 (2007), 251-270; we have read the abstract only) they show for elliptic systems of second order in dimension `n` that among the smooth weights that are homogeneous of degree `2-n` (here -1) only the fundamental matrix, times a constant positive semidefinite matrix, can work.
- A. Cialdea and V. Maz'ya, [arXiv:2108.06299](https://arxiv.org/abs/2108.06299), Theorem 8: in every bounded domain and for every `α > -1` the solution of `Lu = Div F` with zero boundary values lies in `L^{3p}` for some `p > 2`, namely if `(1-2/p)^2` is less than `1/(1+α)` for `α > 0`, or less than `1+α` for `α <= 0`, and `F` is in `L^{3p/(p+1)}`. This holds for all `α`, but it gives an exponent and not bounded solutions; here solutions are bounded, for `α` between `α_*` and `α^*`.
- Cones: M. Dindoš and V. Maz'ya, *arXiv:1007.5495* (J. Math. Sci. 170 (2010)), Theorem 2.1, for every cone and every `ν <= 1/2`. For dimension 3 they credit V. Maz'ya and B. Plamenevskii (1981/82) and the book of V. Kozlov, V. Maz'ya and J. Rossmann (2001). We have not seen these two.
- *Domains with a piecewise smooth boundary.* For every `α >= 0` and every bounded domain whose boundary is piecewise smooth and has no cusps, the field is at most a constant times the maximum of its boundary values: V. G. Maz'ya and B. A. Plamenevskii, *The first boundary value problem for classical equations of mathematical physics in domains with piecewise smooth boundaries*, I and II (in Russian), Z. Anal. Anwendungen 2 (1983), 335-359 and 523-551 ([doi:10.4171/zaa/71](https://doi.org/10.4171/zaa/71), [doi:10.4171/zaa/83](https://doi.org/10.4171/zaa/83)), p. 550 of part II. So for such domains nearly incompressible materials are settled too. The constant depends on the domain.
- K. Kang and S. Kim, [arXiv:1011.3874](https://arxiv.org/abs/1011.3874) (J. Differential Equations 251 (2011)): the bound `N/|x-y|` for Green's matrix in arbitrary domains for systems of this type, with `N` independent of the domain, for `|x-y|` smaller than the distances of `x` and `y` to the boundary.
- *What we did not find:* a wider range than that of Luo and Maz'ya by any method, or an example of unbounded solutions in print. Searched on 17 December 2026: the web; OpenCitations for the papers that cite Maz'ya 2018, Luo and Maz'ya 2007, 2010 and 2015, and Kozlov, Maz'ya and Schwab 1992; DataCite; zbMATH; GitHub; MathOverflow; arXiv's own search. On 18 December 2026 we also searched OpenAlex and MathOverflow and found nothing either. Not searched: Zenodo, MathSciNet and Google Scholar.

## What stays open

Materials a little beyond the range, `α > α^*`, that is `ν > 0.4819`. For all sufficiently large `α`, so for `ν` close enough to 1/2, solutions can be unbounded: `elastic-fields-are-unbounded-for-large-alpha`. Where the change is, isn't known. The test field `Φ_y u` alone is not enough above `α^*`. Also `-0.90616... <= α < α_*`. For `-1 < α < -0.90616...` solutions can be unbounded: `unbounded-elastic-fields-for-alpha-near-minus-one`. The system is elliptic for all these `α`, but `α < 1/3` belongs to no `ν` between -1 and 1/2.

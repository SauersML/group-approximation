---
rg: 2
id: unbounded-elastic-fields-for-alpha-near-minus-one
kind: claim
title: "For -1 < alpha < -(12 - 4 sqrt2)/7 = -0.90616... there are a bounded open set in R^3 and a smooth force with compact support for which the solution of the Lamé system with zero boundary values and finite energy is unbounded"
artifacts: []
distinct_from:
  elastic-fields-are-bounded-in-arbitrary-domains: "That page proves boundedness in every domain for -0.85899... < alpha < 27.63347.... This page shows that it fails for alpha < -0.90616...."
---

**Status, 2026-12-17.** AI proof, AI review. Two AI readers, both asked by the author to look for an error, one of them also started by the author, read the whole proof independently of each other and find it correct. One of them derived the number -0.90616... before opening the page. Each tested the first step in numbers on a body for which the field is known exactly, a thin spheroid. The form with one single domain for all `q` was proposed by one reader, written by the author and read by both. No human expert has read it, and nothing is formalized.

**In plain words.** This is about the equation and not about a real material: `α < 0` belongs to a Poisson ratio above 1, and no elastic material has one. Hold an elastic body fixed along its surface and push it inside with a smooth force. Must the displacement stay bounded, whatever the surface looks like? For `α` between -0.85899... and 27.63347... the answer is yes. For `α` below -0.90616..., near the end `α = -1` of the range in which the equation is elliptic, it is no. The surface that does it consists of thin needles, each much smaller than the one before and turned against it, which come closer and closer to one point.

So ellipticity and a positive energy alone don't give bounded solutions.

## Statement

`Lu = -Δu - α ∇ div u` in `R^3`, `α > -1`. For all these `α` the system is strongly elliptic, and `∫ |Du|^2 + α(div u)^2 >= min(1,1+α) ∫|Du|^2` for `u` in `W_0^{1,2}`, because `∫(div u)^2 <= ∫|Du|^2`. So for every bounded open set and every smooth force with compact support in it there is exactly one solution of finite energy, that is in `W_0^{1,2}`. A real material needs `α > 1/3`; `α < -0.90616...` would be a Poisson ratio between 1 and 1.052.

**Theorem.** *Let `-1 < α < -(12-4√2)/7 = -0.90616...`.*

1. *There are a bounded open set `Ω` and a smooth `f` with compact support in `Ω` such that the solution `u` in `W_0^{1,2}(Ω)` of `Lu = f` is unbounded, although `u` is in `W_0^{1,q}(Ω)` for every `q < 3`. So in this one `Ω` the inequality `sup|u| <= C |Lu|_p^{1/2} |Du|_q^{1/2}`, `p = q/(q-1)`, fails for every `q` in `(1,3)` and every constant `C`.*
2. *Nor is there, for any `q` in `(1,3)`, one constant `C` with which this inequality holds in all bounded open sets with smooth boundary.*

*For every `α > -1` the following holds. If one compact set, held fixed in infinite elastic space that is displaced by `e` at infinity, leads to `|u| > |e|` at one point, then 1 and 2 are true for this `α`.*

Proof: `unbounded-elastic-fields-for-alpha-near-minus-one-proof`.

## The printed question

V. Maz'ya, *Seventy Five (Thousand) Unsolved Problems in Analysis and Partial Differential Equations*, Integral Equations Operator Theory 90 (2018), article 25 ([doi:10.1007/s00020-018-2460-8](https://doi.org/10.1007/s00020-018-2460-8)), p. 23. Section 5.21 takes "α = 1/(1 − 2ν) > −1", `1 < q < 3`, `p = q/(q-1)`, and `L^{1,q}_0(Ω)`, the completion of `C_0^∞(Ω)` in the Sobolev space `L^{1,q}(Ω)`. It says that the condition `α ∈ (α_-, α_+) ≈ (-0.194, 1.524)` (5.16) implies the inequality `|u|_∞ <= C |Lu|_p^{1/2} |∇u|_q^{1/2}` (5.17), "where C is an absolute constant depending only on α". Then:

> Problem 42. Does (5.17) hold for an arbitrary domain Ω ⊂ R^3 without the assumption (5.16)?

So it asks for every domain, with a constant that doesn't depend on the domain, and says nothing on smooth forces. For `α < -0.90616...` part 1 answers it with no, already for one bounded connected domain, a smooth force and any constant, and for a solution that lies in `W_0^{1,2}` and in all the classes `W_0^{1,q}`, `q < 3`. Part 2 says that smooth boundaries don't help if the constant is to be the same for all.

| `α` | does (5.17) hold for all domains and all `u` in `W_0^{1,2}`, with `C` depending on `α` and `q`? |
|---|---|
| `-1 < α < -0.90616...` | no, already in one bounded domain, by this page |
| `-0.90616... <= α < -0.85899...` | open |
| `-0.85899... <= α <= 27.63347...` | yes, by `elastic-fields-are-bounded-in-arbitrary-domains` |
| `27.63347... < α < α_1` | open |
| `α >= α_1`, nearly incompressible materials, with some number `α_1` | no, already in one bounded domain, by `elastic-fields-are-unbounded-for-large-alpha` |

## Why it is true

The force on a held body is `Ce` with a positive matrix `C`, and far away it changes the displacement by `-Φ(x)Ce`, with the fundamental matrix `Φ`. Both matrices turn vectors. For a thin needle with direction `n`, `C` is close to a multiple of the inverse of `Φ` in direction `n`. If `α` is close to -1, each of the two turns can be larger than 45 degrees; then `e·ΦCe` is negative for a suitable position, and the displacement there is longer than `e`. A much smaller turned copy round this point sees a constant field and makes it longer again. Repeated without end, this gives an unbounded field.

## What was known

We found no unbounded solution of the Lamé system in print, for any `α > -1`, and none for another symmetric strongly elliptic system of second order with constant coefficients in `R^3`. What is in print is the opposite, for tame boundaries and for all `α > -1`:

- *Outside one thin cone* solutions are bounded: V. Maz'ya, S. Nazarov and B. Plamenevskii, Mat. Sb. 122(164) (1983), 435-457, Section 4. They calculate the exponents for elasticity, `1/|2 log ε|` up to smaller terms, so positive. This agrees with the picture above: a needle that points at the point in question has `n = θ`, and the two turns cancel.
- *At the vertex of a cone whose boundary is a graph* they are bounded, for self-adjoint systems: V. Kozlov and V. Maz'ya, 1988, as quoted in their paper in Mat. Sb. 182 (1991), p. 638. We have not seen the paper of 1988.
- *In Lipschitz domains of `R^3`* there is a maximum principle for symmetric systems with constant coefficients: G. Verchota, 1996, as quoted by A. Barton and S. Mayboroda, [arXiv:1508.04993](https://arxiv.org/abs/1508.04993), p. 9.

So the boundary can't be Lipschitz. Here infinitely many needles, turned against each other, come close to one point.

- *Unbounded solutions elsewhere:* the same paper of 1983 has them at the vertex of a cone for systems of second order in dimension 4 and higher, for example with complex coefficients. For scalar equations of higher order the vertex of a cone can be irregular if the fundamental solution changes its sign (V. Maz'ya and S. Nazarov, E. B. Davies, as quoted in Maz'ya's survey, Mem. Differential Equations Math. Phys. 64 (2015), p. 8). The reason here is of the same kind: `Φ` is positive, but its product with the force matrix `C` need not be.
- *The same plan for another equation:* Honggang Li, *Counterexamples for polyharmonic Dirichlet problems and m-harmonic capacity*, [arXiv:2611.39554](https://arxiv.org/abs/2611.39554) (29 November 2026), shows for `(-Δ)^m`, with `m = 2` in dimension 9 and higher or `m >= 3` in dimension `2m+3` and higher, that there are a bounded domain and a smooth force with an unbounded solution. Lemma 4.3 there starts from a compact set for which the field at one point is larger in absolute value than far away, and takes smaller and smaller copies of this set out of a ball. The step from one body to an unbounded field on this page is the same. Here the copies are also turned, because the field is a vector. The paper doesn't mention elasticity.
- *The method for positive results:* G. Luo and V. Maz'ya, [arXiv:0901.3186](https://arxiv.org/abs/0901.3186), show that their weighted inequality fails for `α < -0.902`. This is a limit of the method and gives no unbounded solution.
- *Integrability instead of boundedness:* A. Cialdea and V. Maz'ya, [arXiv:2108.06299](https://arxiv.org/abs/2108.06299), Theorem 8: in every bounded domain and for every `α > -1` the solution of `Lu = Div F` with zero boundary values lies in `L^{3p}` for some `p > 2`, namely if `(1-2/p)^2` is less than `1/(1+α)` for `α > 0`, or less than `1+α` for `α <= 0`, and `F` is in `L^{3p/(p+1)}`. So high integrability holds for all these `α`; this page shows that for `α < -0.90616...` boundedness doesn't. The two fit together: our solution is in `W^{1,q}` for every `q < 3`, so in `L^s` for every finite `s`.

Searched on 17 December 2026: the web, and the titles of the works that cite the papers of 1982 and 1983 and a paper of Maz'ya and Rossmann of 1992 (OpenCitations); arXiv's own search; and Maz'ya's survey of 2015, whose Chapter 4 on this system has the range of Luo and Maz'ya and no unbounded solution. OpenAlex and MathOverflow were searched on 18 December (Maz'ya's problem, the Lamé system, bounded and unbounded solutions, irregular boundaries) and found nothing earlier.

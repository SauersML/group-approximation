---
rg: 2
id: flat-held-sets-never-lengthen-displacements
kind: claim
title: "A held set that lies in a plane, however thick it is there, never lengthens the displacement at points of its plane, for every elastic material and up to the incompressible limit; and elastic fields stay bounded near every flat piece of boundary"
artifacts: []
distinct_from:
  thin-held-sets-never-lengthen-displacements: "That page needs a held set that is thin at every scale round the point. Here the set may be as thick as one likes, but it lies in a plane."
  held-bodies-shorten-far-displacements: "That page is about distant points and all shapes. This one is about all points, near ones too, and flat sets."
  elastic-fields-are-bounded-in-arbitrary-domains: "That page has bounds for all held sets, for alpha up to 27.63347.... This one goes up to the incompressible limit, for flat sets."
---

**In short.** For nearly incompressible materials elastic fields can be unbounded: `elastic-fields-are-unbounded-for-large-alpha` shows it for all sufficiently large `α`. In domains with a piecewise smooth boundary they are bounded, by V. G. Maz'ya and B. A. Plamenevskii (1983), and near points round which the held set is thin at every scale, by `thin-held-sets-never-lengthen-displacements`. This page treats one kind of thick sets: all closed subsets of a plane, with holes, slits and tips of any kind. The method, to test the equation with the fundamental solution times the solution, is V. Maz'ya's, and G. Luo and V. Maz'ya used it for this system, for all held sets and a bounded range of `α`. What is added here is the step to the plane, where it works for all large `α`. The bound for points of the plane is the best possible one, `|U| <= |e|`.

**Status, 2026-12-18.** AI proof. One independent AI reader read it in full, did the algebra again and found it correct. No human expert has read it, and nothing is formalized. Searched on 18 December 2026: the web, zbMATH, arXiv, DataCite, OpenCitations and Hexagon. We found no earlier answer for flat sets of any shape. OpenAlex and MathOverflow were searched on 18 December (Maz'ya's problem, the Lamé system, bounded and unbounded solutions, irregular boundaries) and found nothing earlier.

**In plain words.** Hold a thin rigid sheet fixed inside elastic space. It may have any outline and any holes, or be scattered into pieces of one plane. Move everything far away by a vector `e`. Then no point of the plane moves further than `e`, however little the material can be compressed. Outside the plane no point moves further than `√3` times that.

## Statement

`Lu = -Δu - α∇div u` in `R^3`; a material with positive energy has `α > 1/3`. Let `P` be a plane.

1. *Let `α >= -0.86`, `S` a compact subset of `P` of positive capacity, and `e` a vector. Let `U` be the displacement with `LU = 0` outside `S`, `U = 0` on `S` and `U -> e` at infinity. Then `|U(z)| <= |e|` for every `z` in `P` outside `S`. At all other points `|U(z)| <= √3|e|` if `α >= 0`, and `|U(z)| <= 2|e|` if `α < 0`.*
2. *For every `α >= -0.86` there is a number `C` with this property. Let `B` be a ball of radius `R` round a point `z` of `P`, `S` a closed set with `S ∩ B` contained in `P`, and `u` a field in `B` with `u = 0` on `S` and `Lu = 0` outside `S`. Then `|u(y)|^2 <= C` times the mean of `|u|^2` over `B`, for all `y` outside `S` with `|y-z| < R/8`.*
3. *So in a bounded domain with smooth boundary, from which any compact subset of a plane is taken away, the solution of `Lu = f` with `u = 0` on the boundary is bounded, for every smooth `f` that is 0 near the boundary.*

The set `S ∩ B` in statement 2 is only required to be closed. It needn't be thin, connected or regular in any sense.

Proof: `flat-held-sets-never-lengthen-displacements-proof`.

## Why it is true

Test the equation for `w = e - U` with the fundamental matrix times `w`. If the result is at least `|w(z)|^2/2`, then, because `w = e` on `S`, `|w(z)|^2/2 <= e·w(z)`, and this says `|e - w(z)| <= |e|`. In space the estimate is false for `α` above about 39.450 (G. Luo and V. Maz'ya, Theorem 1.2 of the paper quoted below). One can see why it gets worse with `α`: along and across a direction the operator differs by the factor `1+α`, which has no limit. In a plane the same material has an operator with the symbol `|k|(1+κ)` along `k` and `|k|` across, with `κ = α/(α+2)`. So the factor stays below 2, even in the incompressible limit. That is little enough for the estimate. It is proved by splitting the field into powers `r^{is}` and angular modes: for each of them a matrix with two rows has to be positive, and its determinant can be written down.

Below `α = -0.8921...` the weight doesn't work. By calculation it works from there on; the proof given here starts at `-0.8653...`.

## What it doesn't show

- *Nothing about thick sets that aren't flat.* Sets in curved surfaces are on the page `elastic-fields-stay-bounded-near-held-sets-in-surfaces`. For thick sets in general it is false for large `α`: `elastic-fields-are-unbounded-for-large-alpha`.
- The number `C` in statement 2 depends on `α`. Whether it stays bounded for `α -> ∞` isn't settled here. In statement 1 nothing depends on `α`.
- Whether `√3` can be replaced by 1. For 42 random flat sets no point in space, of those tried, moved further than `0.91|e|`.
- What happens for `-0.90616... <= α < -0.8653...`. Below `-0.90616...` a long thin flat ellipse lengthens the displacement at some distant points of its plane, for the same reason as the needles on `held-bodies-shorten-far-displacements`.

## Paths

1. *Sets in a curved surface.* Done, with some constant in place of 1: `elastic-fields-stay-bounded-near-held-sets-in-surfaces`.
2. *Sets near a plane at each scale,* with a plane that may turn slowly from scale to scale. The way of this page doesn't reach them: a layer round a plane allows short waves in the third direction, and there the factor `1+α` is back.
3. *Flat and thin together:* a flat set and a set that is thin at every scale, with the method of `thin-held-sets-never-lengthen-displacements`.
4. *A set in two planes that cross.* This is the simplest thick set that isn't covered.
5. *All points of space.* Is `|U| <= |e|` true outside the plane, too?

## What was known

To test the equation with the fundamental solution times the solution is the way of V. Maz'ya for scalar equations of higher order. For the system here it was carried out by G. Luo and V. Maz'ya, *Wiener type regularity of a boundary point for the 3D Lamé system*, Potential Anal. 32 (2010), 133-151 ([arXiv:0901.3186](https://arxiv.org/abs/0901.3186)), for all held sets and `-0.194 < α < 1.524`. Which weights can work for a system was studied by the same authors in *Weighted positivity of second order elliptic systems*, Potential Anal. 27 (2007), 251-270. For fractional powers of the Laplacian such estimates are due to S. Eilertsen, *On weighted positivity and the Wiener regularity of a boundary point for the fractional Laplacian*, Ark. Mat. 38 (2000), 53-75, which we know by its title and abstract only. By the abstract, the case `κ = 0` of our estimate, the square root of the Laplacian in the plane, lies in the range treated there.

*Cones.* For every cone whose complement has positive capacity, and every `α > 0`, the exponents of the fields near the tip are known to be positive, in every dimension: M. Dindoš and V. Maz'ya, [arXiv:1007.5495](https://arxiv.org/abs/1007.5495), Theorem 2.1. They write that it extends a similar three-dimensional result of V. Maz'ya and B. Plamenevskii, *Properties of solutions of three-dimensional problems of the theory of elasticity and hydrodynamics in domains with isolated singular points* (1981/82), which we know from their paper only. Theorem 2.2 of Dindoš and Maz'ya has bounded fields for cones that are smooth outside the tip. For thin cones and every `α > -1` see V. Maz'ya, S. Nazarov and B. Plamenevskii, Math. USSR-Sb. 50 (1985), 415-437. A flat sector isn't smooth outside its tip, so for it only the exponents are covered there.

*Domains with a piecewise smooth boundary.* For every `α >= 0` and every bounded domain whose boundary is piecewise smooth and has no cusps, the field is at most a constant times the maximum of its boundary values: V. G. Maz'ya and B. A. Plamenevskii, *The first boundary value problem for classical equations of mathematical physics in domains with piecewise smooth boundaries*, I and II (in Russian), Z. Anal. Anwendungen 2 (1983), 335-359 and 523-551 ([doi:10.4171/zaa/71](https://doi.org/10.4171/zaa/71), [doi:10.4171/zaa/83](https://doi.org/10.4171/zaa/83)), p. 550 of part II. So for such domains nearly incompressible materials are settled too. The constant depends on the domain.

*Sheets with a smooth outline.* Near the smooth edge of a smooth surface, with the same condition on both sides, solutions of elliptic systems behave like `r^{1/2+k}`: M. Costabel, M. Dauge and R. Duduchava, *Asymptotics without logarithmic terms for crack problems*, Comm. Partial Differential Equations 28 (2003), 869-926, of which we have read the abstract and the introduction. So for smooth data fields are bounded there, for every elastic material. What this page adds is the arbitrary outline: dust, slits and cusps.

*The operator in the plane.* The operator with the symbol `|k|(I + κk̂k̂^T)` is the square root of `-Δ - (2κ+κ^2)∇div` in the plane. Fractional powers of such operators, and their relation to the elastic half-space, are the subject of J. M. Scott, *The fractional Lamé-Navier operator: appearances, properties and applications*, [arXiv:2204.12029](https://arxiv.org/abs/2204.12029), Theorems 1.1 and 1.3. On p. 3 it says that results for one equation may not hold for this coupled system: "For example, maximum principle techniques cannot be used." The bound `|U| <= |e|` at the points of the plane is of the kind that a maximum principle gives for one equation. Here it comes from the weighted estimate.

The question for all domains is in V. Maz'ya, *Seventy five (thousand) unsolved problems in analysis and partial differential equations*, Integral Equations Operator Theory 90 (2018), Problem 42.

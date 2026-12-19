---
rg: 2
id: elastic-fields-stay-bounded-near-held-sets-in-surfaces
kind: claim
title: "Elastic fields are bounded in every smooth bounded domain from which any compact subset of a smooth surface is taken away, however thick and irregular the subset is, for every elastic material that isn't completely incompressible"
artifacts: []
distinct_from:
  flat-held-sets-never-lengthen-displacements: "That page is about sets in a plane and has the bound |U| <= |e| there. This one is about sets in curved surfaces and has a bound with some constant."
  thin-held-sets-never-lengthen-displacements: "That page needs a held set that is thin at every scale round the point. Here it may be thick, but it lies in a surface."
  elastic-fields-are-bounded-in-arbitrary-domains: "That page has bounds for all held sets, for alpha up to 27.63347.... This one has every larger alpha too, for sets in surfaces."
---

**In short.** For nearly incompressible materials elastic fields can be unbounded: `elastic-fields-are-unbounded-for-large-alpha` shows it for all sufficiently large `α` (V. Maz'ya's Problem 42). So the shape of the boundary matters. In domains with a piecewise smooth boundary they are bounded, by V. G. Maz'ya and B. A. Plamenevskii (1983), and near sheets with a smooth outline this follows from known expansions at the edge. This page shows it for domains whose irregular boundary lies in smooth surfaces: thin held sheets with any outline, any holes and any dust of pieces, flat or curved. The method, to test the equation with the fundamental solution times the solution, is V. Maz'ya's, and G. Luo and V. Maz'ya used it for this system, for all domains and a bounded range of `α`. The splitting of the weighted form, on which the step to curved surfaces rests, is theirs too.

**Status, 2026-12-18.** AI proof. One independent AI reader read it in full and found it correct, after one repair in part (b) of Theorem 3. The proofs of two standard facts, Lemma 3 and the decay of the energy in part (b), come from this reader. Another AI agent checked these two arguments and the places where they are used, and found them right; the last step of Lemma 3 follows its suggestion. It rests on the page `flat-held-sets-never-lengthen-displacements`, which the same reader found correct. No human expert has read it, and nothing is formalized. Searched on 18 December 2026: the web, zbMATH, arXiv, DataCite, OpenCitations and Hexagon. We found no earlier answer for arbitrary compact subsets of a surface. OpenAlex and MathOverflow were searched on 18 December (Maz'ya's problem, the Lamé system, bounded and unbounded solutions, irregular boundaries) and found nothing earlier.

## Statement

`Lu = -Δu - α∇div u` in `R^3`; a material with positive energy has `α > 1/3`.

1. *Let `D` be a bounded domain with smooth boundary and `S` a compact set in `D` that lies in an embedded surface of class `C^1`. Let `f` be smooth and 0 near the boundary of `D∖S`, and `u` in `H^1_0(D∖S)` the solution of `Lu = f`. Then `u` is bounded, for every `α >= -0.86`.*
2. *For every `α >= -0.86` there are `ε > 0` and `C` with this property. Let `Γ` be the graph of a Lipschitz function on a plane with slope at most `ε`, `B` a ball of radius `R` round a point `z` of `Γ`, `S` a closed set with `S ∩ B` contained in `Γ`, and `u` a field in `B` with `u = 0` on `S` and `Lu = 0` outside `S`. Then `|u(y)|^2 <= C` times the mean of `|u|^2` over `B`, for all `y` outside `S` with `|y-z| < R/C`.*

Nothing is asked of `S` but that it is closed and lies in the surface.

Proof: `elastic-fields-stay-bounded-near-held-sets-in-surfaces-pf`.

## Why it is true

Let `V` be the part of the field that the force on `S` makes, and `z = 0`. The force times `ΦV`, with the fundamental matrix `Φ`, is exactly

`|V(0)|^2/2 + R(V)`,

where `R(V)` contains only the gradient of `V` and the difference between `V` and its mean over spheres round 0. So constants drop out. For smooth fields and round spheres this is due to Luo and Maz'ya (Lemmas 2.1 and 2.2 of the paper quoted below); here it is used for spheres that are sheared with the surface. For sets in a plane, `R(V)` is not only positive but at least a fixed part of `∫|∇V|^2/|x|`: this follows from the determinants on the page about flat sets. A surface of small slope changes `R` by a small part of the same integral. So `R` stays positive.

## What it doesn't show

- *Nothing about thick sets that don't lie in a surface,* such as a dense dust of small balls or two crossing plates. For some such sets it is false for large `α`: `elastic-fields-are-unbounded-for-large-alpha`.
- How small the slope has to be. In calculations by the reader on a coarse grid, for four surfaces with slopes up to 1, the form stayed positive.
- `C` and `ε` depend on `α`. Whether they can be chosen for all large `α` together isn't settled.
- No bound with the constant 1, as there is for flat sets.
- Continuity at the points of `S` isn't treated.

## Paths

1. *Two surfaces that cross, or a surface with an edge.* Is the form positive for all sets in two half-planes with a common edge? For the pole on the edge the Mellin transform works too, but the matrices become operators on an interval.
2. *The incompressible limit.* Lemma 1 of the proof has a version with a pressure. This should give constants that don't depend on `α`.
3. *A surface and a set that is thin at every scale, together.*
4. *Why sets in surfaces are easier:* a force in a surface can't have waves in the third direction. In space, waves of short length along and across their direction differ by the factor `1+α`, and with this weight the method does stop there for `α` above about 39.450 (Luo and Maz'ya, Theorem 1.2). A thin layer round a surface already allows them. So this way doesn't reach sets that are only near a surface.

## What was known

G. Luo and V. Maz'ya, *Wiener type regularity of a boundary point for the 3D Lamé system*, Potential Anal. 32 (2010), 133-151 ([arXiv:0901.3186](https://arxiv.org/abs/0901.3186)): the method for this system, for all domains and `-0.194 < α < 1.524`, and the splitting of the form. *Cones.* For every cone whose complement has positive capacity, and every `α > 0`, the exponents of the fields near the tip are known to be positive, in every dimension: M. Dindoš and V. Maz'ya, [arXiv:1007.5495](https://arxiv.org/abs/1007.5495), Theorem 2.1. They write that it extends a similar three-dimensional result of V. Maz'ya and B. Plamenevskii, *Properties of solutions of three-dimensional problems of the theory of elasticity and hydrodynamics in domains with isolated singular points* (1981/82), which we know from their paper only. Theorem 2.2 of Dindoš and Maz'ya has bounded fields for cones that are smooth outside the tip. For thin cones and every `α > -1` see V. Maz'ya, S. Nazarov and B. Plamenevskii, Math. USSR-Sb. 50 (1985), 415-437. More credits are on the page `flat-held-sets-never-lengthen-displacements`. The theorem on weighted norms and exponents that the proof uses goes back to V. Kondratiev (1967). We haven't read that paper; the form that is needed is proved on the proof page. The decay of the energy near a graph of small slope also follows from a theorem of H. Dong and D. Kim on systems in divergence form, *On the L_p-solvability of higher order parabolic and elliptic systems with BMO coefficients*, Arch. Ration. Mech. Anal. 199 (2011), 889-941 ([arXiv:1003.0969](https://arxiv.org/abs/1003.0969)), of which we have read the statement and not the proof.

*Domains with a piecewise smooth boundary.* For every `α >= 0` and every bounded domain whose boundary is piecewise smooth and has no cusps, the field is at most a constant times the maximum of its boundary values: V. G. Maz'ya and B. A. Plamenevskii, *The first boundary value problem for classical equations of mathematical physics in domains with piecewise smooth boundaries*, I and II (in Russian), Z. Anal. Anwendungen 2 (1983), 335-359 and 523-551 ([doi:10.4171/zaa/71](https://doi.org/10.4171/zaa/71), [doi:10.4171/zaa/83](https://doi.org/10.4171/zaa/83)), p. 550 of part II. So for such domains nearly incompressible materials are settled too. The constant depends on the domain.

*Sheets with a smooth outline.* Near the smooth edge of a smooth surface, with the same condition on both sides, solutions of elliptic systems behave like `r^{1/2+k}`: M. Costabel, M. Dauge and R. Duduchava, *Asymptotics without logarithmic terms for crack problems*, Comm. Partial Differential Equations 28 (2003), 869-926, of which we have read the abstract and the introduction. So for smooth data fields are bounded there, for every elastic material. What this page adds is the arbitrary outline: dust, slits and cusps.

The question for all domains is in V. Maz'ya, *Seventy five (thousand) unsolved problems in analysis and partial differential equations*, Integral Equations Operator Theory 90 (2018), Problem 42.

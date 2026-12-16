---
rg: 2
id: varieties-with-free-etale-group-map-to-curves
kind: claim
title: A smooth complex quasi-projective variety whose etale fundamental group is free profinite of rank n >= 2 maps onto an open curve inducing an isomorphism of etale fundamental groups; so a residually finite fundamental group of such a variety with the finite quotients of a free group is free
---

**Setting.** `X` is a connected smooth complex quasi-projective variety, not necessarily projective, and `G = π_1(X)`. The etale fundamental group of `X` is the profinite completion of `G`. Let `R` be the intersection of all subgroups of finite index in `G`.

**Statement.** Suppose that the profinite completion of `G` is isomorphic to that of the free group `F_n`.

1. If `n >= 2`, then there is a surjective morphism `f : X -> C` with connected general fibre onto a smooth curve `C` that is not compact, such that `π_1(C)` is free of rank `n` and `f_* : G -> π_1(C)` is surjective with kernel `R`. So `f` induces an isomorphism of etale fundamental groups.
2. If `G` is residually finite, then `G` is isomorphic to `F_n`, for every `n >= 0`.

**In words.** Remeslennikov asked whether a finitely generated residually finite group with the finite quotients of a free group is free. The answer is yes for fundamental groups of smooth complex quasi-projective varieties. This class contains the groups of complements of hypersurfaces in affine and projective spaces, for example of hyperplane arrangements.

**What was known.**
- For compact Kähler manifolds the completion is never free of positive rank: Bridson, Conder and Reid, *Determining Fuchsian groups by their finite quotients*, https://arxiv.org/abs/1401.3645, Proposition 4.8. Here `X` need not be compact, and free groups do occur.
- Hughes, Llosa Isenrich, Py, Stover and Vidussi, https://arxiv.org/abs/2501.13761, prove rigidity of products of surface groups among residually finite Kähler groups. Catanese, https://arxiv.org/abs/2512.18798, with an appendix by Zalesskii, treats pencils on compact Kähler manifolds through the profinite completion.
- Suciu, *Profinite completions and cohomology jump loci*, https://arxiv.org/abs/2609.38675, Theorem A, shows that an isomorphism of completions matches the characteristic varieties of two smooth quasi-projective varieties up to isogeny. Taking a punctured line as the second variety gives the first step of the proof.
- If `G` itself is free or a free product of cyclic groups, pencils of this kind are known: Cogolludo-Agustín and Elduque, https://arxiv.org/abs/2210.17282, Theorem 1.3, for complements of curves in smooth projective surfaces, with earlier work of Bauer and of Catanese cited there.

The statement for free profinite completions was not found in these papers or elsewhere in the searches of 2026-12-15. It is a short consequence of known theorems, and this is not a priority claim.

**What does not follow.** Nothing is said about singular varieties, or about abstract groups that are not known to be fundamental groups of smooth varieties. If `G` is not residually finite, then only `G/R` is shown to be free. Residual finiteness can fail for fundamental groups of smooth projective varieties (Toledo).

## Attempts

**Through finitely generated normal subgroups.** The first proof showed that the group of the general fibre is a finitely generated normal subgroup whose closure in the free profinite group has infinite index, so it is trivial. It was correct and used orbifold groups of curves. The present proof is shorter: over an open base the Hopfian property is enough.

**Extending the map from a surface section.** In dimension at least three an earlier version extended the map from a general surface section to `X` with the claim that the quasi-Albanese map of an open curve `C` with `b_1(C) >= 2` is a closed embedding. This is false if `C` is a compact curve of positive genus without one point, since then the target is the Jacobian of the compact curve. Now the section is used only to show that the image of the quasi-Albanese map of `X` is a curve.

**Beyond smooth varieties.** For a normal variety the fundamental group is a quotient of the group of the smooth part, and the hypothesis on the quotient does not pass to the smooth part. No argument was found.

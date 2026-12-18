---
rg: 2
id: smooth-joining-rules-are-additions-on-tori
kind: claim
title: "If two diffeomorphisms of compact manifolds are weakly mixing for measures with full support and have a continuously differentiable joining rule in which any two of the three points determine the third, with invertible derivatives, then in suitable coordinates the rule is addition on a torus and time is a linear automorphism"
distinct_from:
  locally-compact-joining-rules-hide-a-compact-group: "there the rule is only measurable, but it must come from a locally compact group that time normalizes. Here no group is assumed, but the rule must be continuously differentiable."
---

**The question behind it.** Three points `x, y, z` move in time, and `y = f(x, z)` with a rule `f` that time respects. Any two of the points determine the third. Such a rule is a multiplication table without any law: nobody says that it is associative, or that there is a group. Which systems allow it? For independent pairs of points this is a case of questions of A. del Junco and D. Rudolph (1984), V. V. Ryzhikov (1992) and T. de la Rue (2005); [the page on locally compact groups](locally-compact-joining-rules-hide-a-compact-group.md) gives the sources. **This page answers it for weakly mixing diffeomorphisms of compact manifolds, if the rule is continuously differentiable and its derivatives are invertible. For measurable rules the questions stay open here.**

**Setting.** `X, Y, Z` are compact manifolds without boundary, each with a `C^1` diffeomorphism `T`. `μ` and `ζ` are `T`-invariant probability measures on `X` and `Z` with full support, and `T` is weakly mixing for each of them. `f : X × Z → Y` is a `C^1` map with `f(Tx, Tz) = T f(x, z)`. The maps `z ↦ f(x, z)` and `x ↦ f(x, z)` are bijective, for every `x` and every `z`, and their derivatives are invertible at every point.

**Theorem.**

1. There are `C^1` diffeomorphisms from `X`, `Y` and `Z` to one torus `R^n/Z^n` that carry the rule to

   `y = x + z`

   and the three maps `T` to one and the same linear automorphism `σ` of the torus. No eigenvalue of `σ` is a root of unity, and if `n > 0`, then some eigenvalue has absolute value above 1.
2. Let `x` and `z` be independent with the laws `μ` and `ζ`. If `y` is independent of `x` and also of `z`, then `μ`, `ζ` and the law of `y` are the Haar measure of the torus. So all three systems have positive entropy if `n > 0`.

**Converse.** Let `σ` be an automorphism of `R^n/Z^n` without roots of unity among its eigenvalues. Then `y = x + z` with the Haar measure is an example, and `x, y, z` are independent in pairs.

**Consequence.** A weakly mixing `C^1` diffeomorphism of a compact manifold with entropy zero, for an invariant measure with full support, has no pairwise independent joining with a rule of this kind, unless the manifold is a point. So **a counterexample to the question of del Junco and Rudolph in which any two points determine the third can't be a smooth picture on compact manifolds.** That is: suppose that its three systems are given as `C^1` diffeomorphisms of compact manifolds, with laws that have full support. Then its rule isn't continuously differentiable, or one of the maps `z ↦ f(x, z)` and `x ↦ f(x, z)` isn't bijective, or one of their derivatives isn't invertible.

**The reason.** Move `x` a little and hold `z`, or move `z` a little and hold `x`: both move `y`. If both movements of `y` are to cancel, then the small movement of `z` determines that of `x`. This gives a linear map `B(x, z)` between the tangent spaces at two points *that know nothing of each other*, and time respects it. Go from `x` to `z`, to another `x'`, to another `z'`, and back to `x`. The eigenvalues of this round trip don't change in time, so by weak mixing they are the same for all round trips, and a trip that turns back at once shows that they are 1. By a theorem of Kolchin there are then directions that all round trips preserve, and an average over the point one doesn't look at removes the rest. So `B(x, z)` splits into a part that depends on `x` and a part that depends on `z`. This means that the tangent spaces have frames which the rules `φ_x : z ↦ f(x, z)` carry into each other. The maps `φ_xφ_(x')^(-1)` then are isometries that preserve a frame. They lie in a compact group, it is transitive and acts freely, and weak mixing makes it abelian.

No hyperbolicity, no entropy and no bound on the dimension is used, and one derivative is enough.

**What each assumption does.**
- *Weak mixing.* Without it there are other groups: let `T` be the identity and `y = xz` in any compact Lie group. The rule needn't even be a group: with `T` the identity every compact smooth loop is an example, such as the octonions of norm 1.
- *Finite dimension.* It is part of the word "manifold", and it is needed: see the sequences of octonions at the end.
- *Compactness.* It gives bounded frames and the compact group. We don't know what happens for manifolds that aren't compact.
- *One derivative.* The proof doesn't work for rules that are only continuous. For these see "What lies beyond".

**What was known.** For *continuous* rules between stationary processes E. Janvresse and T. de la Rue ([arXiv:0704.3358](https://arxiv.org/abs/0704.3358)) prove that an aperiodic process with such a pairwise independent joining has positive entropy; there the spaces are totally disconnected, here they are manifolds. Diffeomorphisms whose derivative is constant in a suitable frame are studied under the name "autonomous" in work on partially hyperbolic diffeomorphisms in dimension three (S. Allout and K. Moghaddamfar, [arXiv:2110.01735](https://arxiv.org/abs/2110.01735)). Their Section 6 shows that a continuous frame of this kind isn't enough for an algebraic picture: every smooth circle extension of a hyperbolic automorphism of the torus of dimension 2 has one. In the theorem above the frame is a conclusion and not an assumption. The lemma in Step 1 of the proof has forerunners for measurable cocycles: S. Popa ([arXiv:math/0512646](https://arxiv.org/abs/math/0512646), Theorem 3.1), for closed subgroups of the unitary groups of finite von Neumann algebras, and A. Furman ([arXiv:math/0608364](https://arxiv.org/abs/math/0608364), Theorem 3.4), for groups with a complete separable metric that is invariant from both sides. There cocycles of a weakly mixing action that become cohomologous on the product of two copies are cohomologous to a homomorphism. The group of invertible matrices of size `n > 1` has no such metric, so the lemma isn't a case of these theorems, and here the frames are continuous. The proof uses the theorem of Kolchin on groups of unipotent matrices, the theorem of S. Bochner and D. Montgomery on groups of differentiable transformations, and the fact that a compact group which is a manifold is a Lie group.

**What was searched.** On 17 December 2026: this graph, the titles on hexagonmath.org, OpenAI's list by title, and the web, for joinings with a smooth rule, for smooth quasigroups and loops with an ergodic automorphism, for equivariant maps from a product of two systems, and for diffeomorphisms that preserve a continuous frame. We found no earlier answer. MathOverflow, DataCite and OpenAlex are not searched for this page.

**What lies beyond.**
1. *Rules that are only continuous.* On compact manifolds: is the rule still addition on a torus? On compact connected spaces of infinite dimension it needn't come from a group: let `x` and `z` be two-sided sequences of octonions of norm 1, multiply them term by term, and let `T` be the shift. With independent terms that are uniform on the sphere of dimension 7, `T` is weakly mixing and `x, y, z` are independent in pairs. Here `T` has infinite entropy. Let `T` be weakly mixing for laws with full support on compact spaces with more than one point, and let the points be independent in pairs. Is the entropy positive for every continuous rule? Without weak mixing it needn't be: on the 3-adic integers let `T` add 1 and let `y = 2x - z`, with the Haar measure. Any two of the points determine the third, they are independent in pairs, and the entropy is 0.
2. *Rules that are only measurable.* This is the question of del Junco and Rudolph for joinings in which any two points determine the third.

**Status.** Proved by hand by an AI agent. Not formalized, and no human expert has read it.

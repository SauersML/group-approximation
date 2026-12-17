---
rg: 2
id: bordism-levels-form-an-n-fold-segal-space
kind: claim
title: "Bordisms with cutting intervals form a symmetric monoidal n-fold Segal space, for every n and every tangential structure (theorem of Calaque and Scheimbauer; proof here without Kan complexes)"
---

**Proved here on paper; read by three AI agents, by no human expert.** Two of them read the proof line by line on 17 December 2026, independently of each other and in a slightly longer version, and found it correct; one of them then compared this version. The points they asked for are built in. The third read both pages as they stand here and found no error. It is not formalised in Lean.

**In plain words.** A bordism is a shape with an entrance and an exit. Two of them can be glued if the exit of one is the entrance of the other. In higher categories "is the same" is replaced by "is connected by a path", so gluing must also work for two shapes whose ends are only connected by a path, and the result must be unique up to deformation. This is the Segal condition. Without it one could not speak of the category of bordisms.

**Whose theorem.** The definition and the theorem are due to D. Calaque and C. Scheimbauer, *A note on the (∞,n)-category of cobordisms*, *Algebr. Geom. Topol.* 19 (2019), 533-655, https://arxiv.org/abs/1509.08906 (numbers of version 2 there: Proposition 5.19 for bordisms without structure; for structures they say after Definition 9.10 that it goes similarly), after J. Lurie, https://arxiv.org/abs/0905.0465. This page gives a proof of ours that goes around one step of theirs. The geometry of the proof, rescaling and then gluing along a smoothed diagonal, is theirs.

## Statement

Fix `n >= 1`, `N`, and numbers `k = (k_1,...,k_n)`. For a smooth manifold `X` without boundary let `F_k(X)` be the set of the following data.

- **Intervals:** smooth functions `a^i_j < b^i_j` on `X`, for `1 <= i <= n` and `0 <= j <= k_i`, with `a^i_{j-1} <= a^i_j` and `b^i_{j-1} <= b^i_j`. The box is `B = {(y,x) : a^i_0(x) < y_i < b^i_{k_i}(x) for all i}`, an open subset of `R^n x X`.
- **A family of n-manifolds:** a smooth submanifold `M` of `R^N x B`, closed in it, proper over `B`, submersive over `X` with fibres of dimension `n`.
- **Regular cuts:** for each `i`, at all points of `M` with `y_i` in some `[a^i_j(x), b^i_j(x)]`, the map `M -> (y_i,...,y_n,x)` is a submersion.
- **Structure (optional):** a map `f : M -> Y` to a fixed space and an isomorphism of the vertical tangent bundle with `f^*ζ`, for a fixed vector bundle `ζ` of rank `n` over `Y`. Framings are the case `Y` = point.

The level `k` is the simplicial set `F_k(Δ^l_e)`, where `Δ^l_e` is the affine space spanned by the simplex. Leaving out an interval restricts `M` to the smaller box; repeating one is a degeneracy. A map of finite pointed sets unites parts or drops them, strictly compatible with everything else.

**Theorem.** For every `n` and `N`, with or without structure:

1. *(Segal condition)* for each direction `i` and `k_i = m + l`, the map from the level `m + l` to the homotopy pullback of the levels `m` and `l` over the level `0` is a weak equivalence;
2. *(essential constancy)* if `k_i = 0`, all degeneracies in the directions after `i` are weak equivalences;
3. *(symmetric monoidal)* for `N -> ∞`, the level of bordisms divided into `m` parts is equivalent to the `m`-th power of the level with one part.

The proof is `bordism-levels-form-an-n-fold-segal-space-proof`. By `research/artifacts/cobordism-cut-points-and-intervals-2026-12-17.md` the same holds for cut points `t_j` instead of intervals; this is the version of our Lean statement of the cobordism hypothesis.

## The step that is replaced

Calaque and Scheimbauer describe the homotopy pullback by triples (bordism, path, bordism). For that they use that every level is a Kan complex, that is, that every horn of simplices can be filled (Lemma 4.5, Proposition 5.11). We could not find the details of this for smooth simplices when a direction has two or more intervals, and there is an example against it.

**Example.** Let `M` be empty, and take two intervals `[0,1] <= [g, 1+g]` in one direction. The order says `g >= 0`. On the three coordinate planes of `R^3` put

`g = (x-y)^2` for `z = 0`, `g = (y-z)^2` for `x = 0`, `g = (x-z)^2` for `y = 0`.

These functions are `>= 0` and agree on the axes, so they form a horn of dimension 3. A smooth extension `G` to `R^3` has value and first derivatives zero at the origin. Each quadratic monomial is seen in one of the planes, so the quadratic part of `G` is `x^2 + y^2 + z^2 - 2xy - 2yz - 2xz`. Hence `G(t,t,t) = -3t^2 + O(t^3)`, which is negative for small `t ≠ 0`. So no extension satisfies `G >= 0`, and the horn has no filler.

The example does not contradict the theorem: it concerns the simplicial set, not its homotopy type. For `n = 1` it does not even touch the step, because only the level over which one takes the pullback has to be a Kan complex.

**Who saw it first.** The objection is made in the thesis of D. Freire de Andrade, https://arxiv.org/abs/2611.19459 (November 2026), which credits V. Marques and G. Granja with the diagnosis and cites D. Christensen and E. Wu for manifolds with boundary or corners. The thesis builds another model, with sheaves on manifolds, for bordisms as an (∞,1)-category, and sketches higher `n`. It raises a second doubt, about condition (2b) of Definition 5.6 (families that are trivial outside the simplex). That condition is not in the definition of framed bordisms (Definition 9.10), and it is not used here.

## The idea of the proof

Families over all smooth manifolds `X` replace simplices. A path is then a family over `X x R` that is constant near both ends, and with such paths the homotopy pullback is again given by triples, by results of I. Madsen and M. Weiss, https://arxiv.org/abs/math/0212321. No horn has to be filled. Before gluing, the intervals are pulled apart; this removes the boundary `g = 0` that causes the example.

## What it does not say

- For the definitions of Calaque and Scheimbauer the theorem covers the framed one (9.10), and the plain one (5.6) without its condition (2b), or with (2b) read as "a trivial bundle outside the simplex", which then holds by itself (their Remark 5.9; two of the readers checked that it does not need (2b)). If (2b) means "constant outside the simplex", nothing is proved here.
- They also ask that `M` is bounded, and the definition above does not. This makes no difference: Step 0 of the proof moves every family into a smaller box whose closure lies in the old one, so by properness the result is bounded, locally in `X`, and bounded families stay bounded on the way. So the levels with and without this condition are equivalent. If one bound over the whole simplex is meant, use section 5.1 of the text on cut points and intervals. The condition has to be removed before gluing: gluing a path of bounded bordisms can give an unbounded one.
- Nothing about the cobordism hypothesis itself, see `cobordism-hypothesis`.
- Nothing about completeness of the Segal space. For large `n` it is not complete, and one passes to the completion.
- We looked for a correction or another complete proof for this model by web search on 17 December 2026 and found none. That is not a claim to be first.

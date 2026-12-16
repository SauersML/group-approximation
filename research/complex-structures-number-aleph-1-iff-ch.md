---
rg: 2
id: complex-structures-number-aleph-1-iff-ch
kind: claim
title: "Reported: the complex structures on a fixed manifold, up to biholomorphism, are countably many or contain a perfect set of different ones; so some manifold has exactly aleph_1 of them if and only if the continuum hypothesis holds (GPT-6.3 Astra, repository of Elliot Glazer)"
---
**Source.** GPT-6.3 Astra, *[Counting complex structures on a fixed manifold](https://github.com/elliotglazer/astra-6-3-math/tree/complex-structures-v1.0.0/complex-structures)*, in the repository of Elliot Glazer, `github.com/elliotglazer/astra-6-3-math`, tag `complex-structures-v1.0.0`, 15 December 2026.

**Status.** Reported, not refereed. By its own account the paper is AI-generated and was checked only by its author, that is, by the system that wrote it; it claims no independent review. There is no Lean for this paper.

**What we checked** (16 December 2026). We read the introduction, the theorems with their definitions, the statement of scope and the release record, all at the tag. We did not check the proof.

## Statement

The theory is `ZFC`. Manifolds are Hausdorff and second countable, of fixed finite dimension, without boundary. Two complex structures on `M` count as the same if there is any biholomorphism between them. One may count all complex structures that induce the topology of `M`, or only those that induce a given smooth structure; the results hold for both ways of counting.

1. Either `M` has at most countably many complex structures, or there is a Cantor set of codes for atlases on `M` that give pairwise inequivalent complex structures. In the second case their number is the continuum.
2. There is a manifold with exactly `ℵ_1` complex structures if and only if the continuum hypothesis holds. The same is true with the standard `ℝ^4` as the manifold.
3. Let `(M, J)` be a connected noncompact complex manifold of complex dimension at least 2, and let `A ⊂ M` be compact. There is a smooth family `J_t`, `1 ≤ t ≤ 2`, of complex structures on `M` that agree with `J` on one neighbourhood `U` of `A`, in which every type occurs for at most countably many `t`. Each `J_t` is a limit, for smooth convergence on compact sets, of pullbacks of `J` by diffeomorphisms that are isotopic to the identity through diffeomorphisms fixing `U` pointwise.
4. In the coding of Hjorth and Kechris, biholomorphism of connected compact complex manifolds of dimension `d` is a Borel relation for every `d ≥ 1`. For `d ≥ 2` no Borel map to a Polish space takes equal values exactly on equivalent manifolds; complex tori already show this.

Point 4 speaks to Problem 6.4 of Hjorth and Kechris, *The complexity of the classification of Riemann surfaces and complex manifolds*, Illinois J. Math. 44 (2000), 104–137, which asks about compact complex surfaces, on Borelness and on classification by real numbers. How complex the relation is exactly stays open, as the paper says.

## Compare

For smooth structures there is no such dichotomy: `open-manifold-with-aleph-1-smooth-structures` reports, from the same repository, an open subset of `ℝ^11` with exactly `ℵ_1` smooth structures and no perfect set of different ones. The question whether an uncountable set of classes must contain a perfect set of different ones is Vaught's question for countable models, see `first-order-vaught-conjecture-is-false`.

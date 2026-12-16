---
rg: 2
id: micro-supported-groups-are-monotileable
kind: claim
title: Every group with a faithful micro-supported action on a Hausdorff space is monotileable
---
**Definitions.** A *tile* of a group G is a subset T such that G is a disjoint union of left translates cT, c in C. G is *monotileable* if every finite subset of G lies in a finite tile. An action of G by homeomorphisms on a nonempty Hausdorff space X is *micro-supported* if for every nonempty open set U some nontrivial element of G is supported in U, that is, fixes every point outside U.

**Statement.** Let G be a group with a faithful micro-supported action on a nonempty Hausdorff space. Then G is monotileable. G need not be countable. For amenable G this does not say that the tiles can be chosen almost invariant (Følner), which some authors include in the definition.

**Examples.** Thompson's groups F, T and V, acting on the unit interval, the circle and the Cantor set. The topological full group of a minimal homeomorphism of the Cantor set, and its derived subgroup; among these derived subgroups are finitely generated, infinite, simple, amenable groups (simple and finitely generated for minimal subshifts by Matui, amenable by Juschenko and Monod). For every group Γ, the wreath product V ≀ Γ = (⊕_Γ V) ⋊ Γ, acting on Γ × (Cantor set). So every group is both a subgroup and a quotient of a monotileable group.

**Idea.** Small commuting elements near a few points, moved around by F, form a finite box B, and a box tiles G. Cut B into |F| pieces according to where an element of G puts these points, and multiply the piece belonging to f by f on the right. The new set still tiles G, with the same centres, and after a translation it contains F.

**What was known.** Whether every group is monotileable is an open question of Chou (1980) and Weiss (2001), see `every-group-is-monotileable`. Known cases are residually finite, elementary amenable, acylindrically hyperbolic and one-relator groups (MacManus and Mineh, [arXiv 2401.09545](https://arxiv.org/abs/2401.09545)). We found no earlier statement for Thompson's groups or for infinite simple amenable groups. Searched on 2026-12-16: this graph, arXiv listings, Zenodo and four web searches.

---
rg: 2
id: every-fg-group-can-be-forced-into-a-qi-class
kind: claim
title: "For every finitely generated group K there is a finitely generated group G such that every group quasi-isometric to G contains K"
distinct_from:
  every-fg-group-embeds-in-a-qi-rigid-group: "There K lies in a rigid group G, and a group that looks like G agrees with G only up to finite index and finite kernels. Here K itself, not only a part or a quotient of it, is a subgroup of every group that looks like G."
  qi-classes-with-no-group-that-can-be-imitated: "That is about soficity, hyperlinearity and MF, for special groups K of finite asymptotic dimension. Here K is any finitely generated group, and every property that passes to subgroups is covered."
---

**In plain words.** From far away one sees very little of a group: usually not its finite subgroups, not how its pieces are glued, not whether finite things can imitate it. But every group `K` can be made visible: there is a larger group `G` such that everybody who looks like `G` from far away has `K` inside.

**Theorem.** Let `K` be a finitely generated group. There is a finitely generated group `G` that contains `K` such that every finitely generated group quasi-isometric to `G` has a subgroup isomorphic to `K`. If `K` is finitely presented, then `G` can be chosen finitely presented. If `K` is torsion-free, then `G` can be chosen torsion-free.

**Corollary 1.** There is a finitely presented group `G` such that every finitely generated group quasi-isometric to `G` contains *every* finitely presented group.

**Corollary 2.** Let `Prop` be any property of groups that depends only on the isomorphism class and passes to subgroups. If some finitely generated group does not have `Prop`, then there is a finitely generated group `G` such that no finitely generated group quasi-isometric to `G` has `Prop`.

**Corollary 3.** No finitely generated group quasi-isometric to the finitely presented group of Corollary 1 is sofic, or hyperlinear, or MF.

(For Corollary 3 use that Brin's finitely presented group `2V` has none of the three properties, `brin-2v-trivial-maps-to-matrix-ideal-quotients`.)

**Three steps.**

1. *Hide `K` from central extensions.* `K` lies in a finitely generated group `M` such that every central extension of `M` splits over `K`. For this we apply twice the *mitosis* of Baumslag, Dyer and Heller: add an `s` that moves `K` to a commuting copy of itself and a `d` that moves `K` to the diagonal.
2. *Hide it from finite quotients.* Put `M` into a group `S` that has no finite quotients.
3. *Make it visible.* Put `S` into a group `G` that is rigid from far away (`every-fg-group-embeds-in-a-qi-rigid-group`).

A group that looks like `G` is `G` up to finite index and finite kernels. Finite index cannot hurt `S`, and finite kernels cannot hurt `K`.

**What was known.** Mitosis: G. Baumslag, E. Dyer and A. Heller, *The topology of discrete groups*, J. Pure Appl. Algebra 16 (1980). Embeddings in groups without finite quotients: M. Bridson, *Controlled embeddings into groups that have no non-trivial finite quotients*, https://arxiv.org/abs/math/9810188. Rigidity: see `every-fg-group-embeds-in-a-qi-rigid-group`. We made five short web searches on 16 December 2026, read mostly excerpts, and found no theorem of this kind; no priority is claimed.

**Status.** Written proof by an AI agent, checked by one AI reader; a few missing words and one wrong title named in the review were corrected afterwards. No human expert and no proof assistant has checked it.

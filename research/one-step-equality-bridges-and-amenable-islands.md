---
rg: 2
id: one-step-equality-bridges-and-amenable-islands
kind: claim
title: "Amenable islands joined by bridges: for a fixed finite generating set the inequality of Lyons, Pichot and Vassout between the isoperimetric constant and the first L2-Betti number is an equality exactly if G = A * F with A amenable, F a free product of copies of Z and Z/2, and the natural generators"
distinct_from:
  enrichment-rate-betti-number-and-trees: that page says when many steps (already two) are as cheap as possible, and the answer is trees and amenable groups; this one says when a single step is, and more groups appear.
---

![The network of Z/2 * Z/3: triangles joined by bridges. Four triangles are marked; they have 12 places and only 6 ways out, all of them bridges](artifacts/ga-l2/islands.svg)

Let `G` be an infinite group with a finite symmetric generating set `S` that does not contain 1, let `Y` be the Cayley graph and `b` the first L2-Betti number of `G`. For a finite non-empty set `K ⊂ G` let `∂K` be the set of the elements outside `K` that are neighbours of `K`, and `∂_E K` the set of the edges between `K` and its complement. Clearly `|∂K| ≤ |∂_E K|`. Lyons, Pichot and Vassout proved

`|∂_E K| ≥ |∂K| ≥ 2b|K|` for all `K`

(*Uniform non-amenability, cost, and the first ℓ²-Betti number*, Groups Geom. Dyn. 2 (2008), 595–617, arXiv:0711.0393: Section 3 for edges, the note added in proof on p. 598 of the published version for vertices; see also the notes of Lyons's talk at MSRI, 19 September 2011). In the language of coins: if everybody holds one coin and may pass it on over one edge, everybody can have `1 + 2b` coins, rounded down. For which networks is `1 + 2b` the true number?

**Theorem.** The following are equivalent.

1. `inf |∂K|/|K| = 2b`.
2. `inf |∂_E K|/|K| = 2b`.
3. `G = A * F`, where `A` is an amenable group and `F` is a free product of finitely many copies of `Z` and `Z/2`, and `S` consists of generators of `A` and of the natural generators of `F` (one generator of each factor, and the inverses). Here `A` or `F` may be trivial.

If these hold and `F` has `s_1` natural generators (counted with their inverses), then `2b = s_1 - 2/|A|`, with `2/|A| = 0` for infinite `A`.

**The picture.** An edge of `Y` is a *bridge* if `Y` falls apart when one takes it away. If `F` is not trivial, `Y` consists of copies of the Cayley graph of `A`, the islands, which are joined by bridges as in a tree. The theorem says that the first step is as cheap as `b` allows exactly if the network looks like this, and every island contains sets with almost no border inside the island (a finite island is such a set itself).

**Examples.**

- *Islands without bridges:* `F = 1`. These are the amenable groups, with `b = 0`.
- *Bridges without islands:* `A = 1`. These are the trees, for example the free groups with free generators.
- *Infinite islands:* `Z² * Z` with the natural generators; `2b = 2`.
- *Finite islands:* `Z/2 * Z/3 = PSL_2(Z)` with the natural generators; `2b = 1/3`. Good sets are unions of many triangles that hang together.
- *Not of this form:* in `Z/3 * Z/3` with the natural generators, and in `Z² * Z²`, `F_2 × Z/2` and surface groups of genus at least 2 with any generators, the inequality is strict.

**Corollary.** If `G` is not amenable and has only one end, then the inequality is strict for every `S`. If `G` has an `S` with equality, then `b` is an integer, or half an integer, or one of these minus `1/n`, where `n` is the order of a finite subgroup of `G`.

**The infimum over all generating sets.** Let `h(G)` be the infimum of `|∂_E K|/|K|` over all `K` and all finite `S`. So `h(G) ≥ 2b`, and by the theorem `h(G) = 2b` with an `S` that attains it exactly if `G` is isomorphic to some `A * F` as in 3. But `h(G) = 2b` can also happen in the limit only. For `b = 0` this is known: Osin showed `h = 0` for the Baumslag-Solitar groups `BS(p,q) = ⟨a, t | t⁻¹a^p t = a^q⟩` with coprime `p, q > 1`, which are not amenable. For `b > 0` take `BS(2,3) * Z`: here `h = 2b = 2`, and no `S` attains it.

**Why it is so.** If `b = 0`, equality says that `G` is amenable, by Følner's theorem. Let `b > 0`. The free uniform spanning forest is a random forest in `Y` with `2 + 2b` edges at each place on average. A set `K` with `|∂K|` close to `2b|K|` wastes nothing: almost every neighbour of `K` hangs on `K` by one single edge, and for almost all of them this edge belongs to the forest with a probability close to 1. But an edge that lies on a cycle with `ℓ` edges is missing in the forest with probability at least `1/ℓ`. So almost all edges that lead out of `K` lie on no cycle at all: they are bridges. Bridges split the group into a free product, and as `K` is hardly ever left by another edge, the islands are amenable.

**Together with the page on two steps** (`enrichment-rate-betti-number-and-trees`): let `m(r) = inf |K·B(r)|/|K|`. The first step can be as cheap as possible, `m(1) = 1 + 2b`, for all groups `A * F` as above. The first two steps can be so, `m(2) = (1 + 2b)²`, only if `G` is amenable or `Y` is a tree. In the second case all edges are bridges, and one can choose `A` trivial.

**What is known.** We found no earlier statement of the equality case (two searches on 2026-12-16, and the paper of Lyons, Pichot and Vassout, which gives the free groups; MathSciNet was not used). For measured equivalence relations the situation is different: for an ergodic relation `R` of type II₁ with finite cost `C(R)`, Pichot and Vassout (*Le coût est un invariant isopérimétrique*, arXiv:0903.0911) proved that the corresponding constant `h(R)` is always equal to `2C(R) - 2`.

**Open.** Which groups have `h(G) = 2b`? For groups `A * F` it holds as soon as `h(A) = 0`. Is there a group with one end, `b > 0` and `h(G) = 2b`? Among the torsion-free groups that satisfy the strong Atiyah conjecture there is none. For these groups the first question is reduced to the case `b = 0`: if `b > 0`, then `h(G) = 2b` if and only if `G ≅ A * F_b`, where `A` is nontrivial, has first L2-Betti number 0, and `h(A) = 0` (see `matroid-of-generators-and-sharp-gaps`).

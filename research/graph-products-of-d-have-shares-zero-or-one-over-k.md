---
rg: 2
id: graph-products-of-d-have-shares-zero-or-one-over-k
kind: claim
title: A graph product of copies of D is imitated by D with share 1/k or not at all, and free products are not well defined on imitation degrees
distinct_from:
  copies-of-a-hyperbolic-group-are-logarithmically-apart: that computes the shares for direct powers of D, and D * D; this treats all graph products of copies of D.
  sofic-radical-does-not-determine-the-imitation-degree: that shows that some degrees are not closed under free products; this shows that closure under free products is not a property of the degree.
---

Notation as in `imitation-order-carries-the-sofic-radical`. Let `D` be a nontrivial torsion-free hyperbolic group without nontrivial sofic quotients (`copies-of-a-hyperbolic-group-are-logarithmically-apart`). For a finite graph `Y` (no loops, no double edges) with at least one vertex let `D^Y` be the graph product: one copy of `D` for each vertex, and copies commute if their vertices are joined by an edge.

**Theorem.**
1. If some three vertices of `Y` span exactly one edge, then `D^Y` is not below `D^m` for any `m`, and not below a direct sum of copies of `D`.
2. Otherwise `Y` is complete multipartite: the vertices are divided into `k` parts, and two vertices are joined exactly if they lie in different parts. Then `c(D^Y | D) = 1/k`.
3. `D` and `D^2` have the same degree for `<=`, and `D * D` is below `D`. But `D^2 * D^2` is not below `D^2`. So the degree of `G * G` is not determined by the degree of `G`, and "`G * G` is below `G`" is not a property of the degree.

**Credit.** Statement and proof were found by the agent `fb-book` while writing a book chapter on this order.

**What is known.** The mechanism of part 1 is known for free groups: if `B` is not fully residually free and `A != 1`, then `A * B` is not residually free, and the witness is a commutator of the same kind. See H. Wilton, *Residually free 3-manifolds*, https://arxiv.org/abs/0802.0883, Lemma 1.8, who refers to B. Baumslag, *Residually free groups*, Proc. London Math. Soc. 17 (1967), Theorem 6. New here, as far as we found (one web search, 2026-12-16, listed in the review), are the passage from homomorphisms to imitation and the exact shares. This is not a claim of priority.

**Open.** Is the degree of a free product well defined for the strong relation `<=_1`? In part 3 the groups `D` and `D^2` have different degrees for it.

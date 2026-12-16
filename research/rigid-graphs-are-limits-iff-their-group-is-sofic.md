---
rg: 2
id: rigid-graphs-are-limits-iff-their-group-is-sofic
kind: claim
title: A graph with a discrete symmetry group and finitely many orbits is a limit of finite graphs exactly when the group is sofic, so every finitely generated nonsofic group has an unlabelled Cayley graph that is not a limit
distinct_from:
  typical-infinite-networks-have-no-finite-models: "That is about the set of all unimodular random graphs. This is about single graphs with many symmetries, and it provides the example that is used there."
---

**Status (2026-12-16).** Written proof by an AI agent, checked by one AI reader. No human expert and no proof assistant has checked it.

Graphs are simple, connected, locally finite, and have no labels, colours or directions. (The finite graphs in a sequence need not be connected. The root then sees its component.) Let a group `Gamma` act on a graph `G`, freely on the vertices and with finitely many orbits of vertices. Choose one vertex in each orbit, and let the root be one of them, each with the same probability. This is a unimodular random rooted graph. We say that `G` *is a limit of finite graphs* if it is a limit of finite graphs with a uniform random root (the local, or Benjamini--Schramm, limit). For a Cayley graph the root is the identity.

If `Gamma` is sofic, then `G` is a limit of finite graphs. The converse is a problem, because the labels of the generators are forgotten: finite graphs that look like `G` do not come with permutations.

**Theorem 1.** Suppose that only finitely many automorphisms of `G` fix a given vertex. Then `G` is a limit of finite graphs if and only if `Gamma` is sofic.

**Theorem 2 (three neighbours are enough).** For every finitely generated group `Gamma` there is a graph with at most three neighbours at each vertex, on which `Gamma` acts freely on the vertices with finitely many orbits, and which has no other automorphisms. It is a limit of finite graphs if and only if `Gamma` is sofic.

**Corollary 3 (Cayley graphs).** Every finitely generated group `Gamma` has a finite generating set such that the unlabelled Cayley graph is a limit of finite graphs if and only if `Gamma` is sofic. In particular every finitely generated nonsofic group has a Cayley graph that is not a limit of finite graphs.

**Example.** Brin's group `2V` is finitely generated and not sofic (`brin-2v-trivial-maps-to-matrix-ideal-quotients`). So there is an infinite graph with at most three neighbours at each vertex whose symmetry group is exactly `2V`, and there are a radius `R` and an `eps > 0` such that in every finite graph the frequencies of the balls of radius `R` differ from those of this graph by at least `eps`.

**In plain words.** In a graph without symmetries that fix a point, every vertex can find out from its surroundings which neighbour is which. So the labels are not lost when they are erased. If finitely many symmetries fix a point, then finitely many labellings are possible at each vertex, and the proof uses all of them at once.

**What was known.** A. Timar, *Approximating Cayley diagrams versus Cayley graphs*, https://arxiv.org/abs/1103.4968, asks whether `Gamma` must be sofic if one of its unlabelled Cayley graphs is a limit of finite graphs, and shows that the labels cannot always be put on a given sequence of finite graphs. Theorem 1 gives the answer yes for the Cayley graphs with a discrete automorphism group. The question in general is not touched. That a graph with three neighbours at each vertex can keep the group is known too: T. Gelander, *Counterexamples to the continuous Aldous--Lyons conjecture*, https://arxiv.org/abs/2610.08581, Proposition 4.3, constructs for every finitely generated `Gamma` a cubic graph with a free action of `Gamma` that can be a limit of finite graphs only if `Gamma` is sofic, and Corollary 7.1 there gives graphs that are not limits. So the example above is not new, up to the exact symmetry group. Theorem 2 adds that there are no other automorphisms. Corollary 3 needs the theorem of P.-H. Leemann and M. de la Salle that every finitely generated group has a Cayley graph of this kind (*Cayley graphs with few automorphisms: the case of infinite groups*, https://arxiv.org/abs/2010.06020, Corollary 1.3). C. Lyons, G. Terlov and Z. Vidnyanszky, https://arxiv.org/abs/2505.06215, Appendix A, encode finite Schreier graphs by a very similar construction. Web searches on 2026-12-16 (the queries are in the review) found no statement of Theorem 1 or Corollary 3. Only excerpts were read, and no priority is claimed.

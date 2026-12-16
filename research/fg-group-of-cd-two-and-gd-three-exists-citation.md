---
rg: 2
id: fg-group-of-cd-two-and-gd-three-exists-citation
kind: route
title: Citation of the OpenAI preprint on the Eilenberg--Ganea conjecture, with an outline of its proof
target: fg-group-of-cd-two-and-gd-three-exists
requires: []
---

**Source.** OpenAI, *A finitely generated counterexample to the Eilenberg--Ganea conjecture*, 23 September
2026, 25 pages,
https://raw.githubusercontent.com/openai/math/main/preprints/A-finitely-generated-counterexample-to-the-Eilenberg-Ganea-conjecture-September-23-2026/paper.pdf
(SHA-256 `bbc781ac6f1739388fb537680e6597ddcfdce94978578b2e413666e592d1875d`). This is an **unrefereed
preprint**. The repository says that its manuscripts were produced by an unnamed
internal OpenAI model; it names no human author for this one. The
proof is theirs; nothing here is new.

**Statement used.** Theorem 1.1 is the target claim, including the choice of `G` and the sentence on
classifying spaces of any size.

**How far it was read.** All 25 pages were read on 2026-12-15 by the author of this route and by a fresh
reviewer (see the review of this route).

**Outline of the proof.** Labels are unit quaternions on the oriented edges of a graph; the inverse label goes
on the reversed edge.

1. *The group (Section 4).* `L` is acyclic, and its fundamental group has a nontrivial homomorphism `alpha` to
   `SU(2)`. `G` acts freely, with finitely many orbits of cells, on the level set `X` of the height function on
   the universal cover of the Salvetti complex. `X` is an acyclic 2-complex with vertex set `G`. So `cd G <= 2`;
   equality holds because a 2-simplex of `L` gives a subgroup `Z^2`. The boundaries of finitely many triangles form a free basis of the cycle module of the graph of `X`.
2. *If `gd G <= 2`, small labels are rigid (Theorem 3.1).* Then there is `eta > 0` such that every labelling
   within `eta` of 1 with product 1 around each triangle has product 1 around every closed path. For the proof,
   a presentation from a 2-dimensional `K(G, 1)` is changed so that finitely many relators have the same
   boundary chains as the triangles, and the other relators are independent in the extra generators. On finite
   quotients of `G` any finite set of these other equations is solved by a degree argument for word maps on `SU(2)^m`
   (Lemma 2.1). A quadratic estimate keeps the finitely many special products near 1. Residual finiteness and
   compactness give a solution on `G`, and the same estimate then makes the special products equal to 1. Now all relators of an actual presentation
   of `G` hold, so every closed path has product 1.
3. *Small labels that are not rigid (Proposition 5.1).* For every `epsilon > 0` there is a labelling within
   `epsilon` of 1, with product 1 around each triangle, whose product around some closed path is not 1. The
   direction of a long reduced word changes slowly, which gives a map from the graph of `X` to `L` with small
   images of edges and of triangle boundaries that still traces a chosen loop of `L`. The labels are pulled back through
   `alpha`.
4. Steps 2 and 3 contradict each other, so `gd G > 2`. The universal cover of the Salvetti complex gives
   `gd G <= 3`.

**Independence.** The proof does not use `nonsingular-systems-over-groups-are-solvable` or the Whitehead
conjecture. It uses that `G` is residually finite, and of `L` only that it is a finite connected acyclic flag
complex of dimension 2 whose fundamental group has a nontrivial homomorphism to `SU(2)`.

**Formal check (reported, not rerun).** The Lean statement released with the preprint
(https://github.com/openai/math/blob/main/lean/ComparatorChallenges/EilenbergGanea.lean) is about an explicit
flag graph and says: finitely generated, residually finite, cohomological dimension 2, a classifying space of
dimension at most 3, and none of dimension at most 2, of any cardinality. That file is the statement only and
ends in `sorry`; the proof is in `lean/OAI/Topology/EilenbergGanea/` of the same repository. It was not
compiled here.

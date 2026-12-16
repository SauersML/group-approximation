---
rg: 2
id: closed-aspherical-manifold-no-hadamard-actions
kind: claim
title: "Some closed aspherical smooth manifold has a fundamental group whose every isometric action on a Hadamard manifold is trivial (a question of Belegradek); it also has no nontrivial finite cover"
distinct_from:
  smooth-cat-minus-one-4-manifold-not-riemannian: there a subgroup of the fundamental group of a closed manifold has a fixed point on every Hadamard manifold; here the whole fundamental group acts trivially
  closed-aspherical-manifold-generated-by-copies: that is the general construction; this is its application to groups without actions on Hadamard manifolds
---

A Hadamard manifold is a complete simply connected Riemannian manifold of nonpositive sectional curvature, of finite dimension.

**Statement.** In every dimension `>= 6` there is a closed aspherical smooth manifold `P` with the following properties.

1. Every action of `pi_1(P)` by isometries on a Hadamard manifold is trivial.
2. `pi_1(P)` has no nontrivial finite quotient. So `P` has no connected finite covering except itself, and it is orientable.
3. Every homomorphism from `pi_1(P)` to `GL_m(k)`, for any field `k` and any `m`, is trivial.

Route: `closed-aspherical-manifold-no-hadamard-actions-proof`.

**Status** (2026-12-16): read by two AI referees who did not write it, both "correct". The first read an earlier version, for PL manifolds. The second read the present smooth version in full, with special attention to the dimension and the group `H`, asphericity after gluing where the hypersurfaces meet, the lemma on the dying boundary circle, which actions `H` is known not to have, smoothness, and the wording of the question; the small repairs made after that were read once more by the second referee. No human expert has reviewed it, and it is not formalized.

**The question.** I. Belegradek, *Topology of open nonpositively curved manifolds*, in: Geometry, Topology, and Dynamics in Negative Curvature, London Math. Soc. Lecture Note Series 425, Cambridge University Press 2016, pp. 32--83; arXiv:1306.1256. The Section "Homotopy obstructions (after Gromov and Izeki-Nayatani)" considers groups `G` such that

> (a) any isometric `G`-action on a Hadamard manifold has a fixed point

and ends with the question, word for word (Question 12.3, page 24 of the arXiv version 3),

> Is there a closed aspherical manifold whose fundamental group satisfies (a)?

The wording is that of the arXiv version; we have not seen the printed one. The paper has the convention that "unless stated otherwise, manifolds are smooth", and its Hadamard manifolds are complete simply connected manifolds of curvature `<= 0`, so of finite dimension. The manifolds here are smooth. Part 1 answers the question with yes. He notes that the reflection group trick puts a group with (a) *into* the
group of a closed aspherical manifold. The point is to have (a) for the whole group.

**What does not work.** The group of a closed manifold with a Riemannian metric of nonpositive curvature acts freely on a Hadamard manifold. The groups that come from reflections act through infinite Coxeter groups, which are linear.

**Other dimensions.** The statement also holds in dimensions 4 and 5, with the same group `H`, by a different construction: see `closed-aspherical-n-manifold-generated-by-copies` (one AI referee, "correct"; a second one is reading it). In dimensions 1 to 3 part 2 is impossible, because the groups are infinite and residually finite (in dimension 3 by J. Hempel and geometrization).

**Can it be put together from known results?** The two ingredients are known: groups of type F with (a), and the reflection group trick. Together they give (a) for a subgroup only. The existence in dimension 12 follows in about a page from the group `H` and a theorem on pullbacks of corners in M. W. Davis, *Right-angularity, flag complexes, asphericity*, arXiv:1102.4670, Theorem 3.8. The AI agent pal-scout of this project found this on 2026-12-16, after the construction here; the proof is written out, and was read by an AI referee, at `aspherical-12-manifold-generated-by-four-copies`. The construction here, `closed-aspherical-manifold-generated-by-copies`, gives every dimension `>= 6`. No expert has been asked.

**Searched** on 2026-12-16: this graph, the web and arXiv by web search, and the list of citing papers in Semantic Scholar (nine entries, titles only). We found no earlier answer to the question, and no earlier closed aspherical manifold
without finite covers. M. Amir and N. Lazarovich, *Simple lattices in products of Davis complexes*, arXiv:2605.09493 (2026), say that all known finitely presented simple groups have cohomological dimension 2 or infinity; `pi_1(P)` is not claimed to be simple.

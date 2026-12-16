---
rg: 2
id: closed-aspherical-manifold-no-hadamard-actions
kind: claim
title: "Some closed aspherical manifold has a fundamental group whose every isometric action on a Hadamard manifold is trivial, and has no nontrivial finite cover (a question of Belegradek)"
distinct_from:
  smooth-cat-minus-one-4-manifold-not-riemannian: there a subgroup of the fundamental group of a closed manifold has a fixed point on every Hadamard manifold; here the whole fundamental group acts trivially
  closed-aspherical-manifold-generated-by-copies: that is the general construction; this is its application to groups without actions on Hadamard manifolds
---

A Hadamard manifold is a complete simply connected Riemannian manifold of nonpositive sectional curvature, of finite dimension.

**Statement.** In every dimension `>= 6` there is a closed aspherical manifold `P` with the following properties.

1. Every action of `pi_1(P)` by isometries on a Hadamard manifold is trivial.
2. `pi_1(P)` has no nontrivial finite quotient. So `P` has no connected finite covering except itself, and it is orientable.
3. Every homomorphism from `pi_1(P)` to `GL_m(k)`, for any field `k` and any `m`, is trivial.

Route: `closed-aspherical-manifold-no-hadamard-actions-proof`.

**The question.** I. Belegradek, *Topology of open nonpositively curved manifolds*, arXiv:1306.1256, Section "Homotopy obstructions (after Gromov and Izeki--Nayatani)", considers groups `G` such that (a) "any isometric `G`-action on a Hadamard manifold has
a fixed point". The section ends with: "Is there a closed aspherical manifold whose fundamental group satisfies (a)?" Part 1 answers it with yes. He notes that the reflection group trick puts a group with (a) *into* the
group of a closed aspherical manifold. The point is to have (a) for the whole group.

**What does not work.** The group of a closed manifold with a Riemannian metric of nonpositive curvature acts freely on a Hadamard manifold. The groups that come from reflections act through infinite Coxeter groups, which are linear.

**Not covered here.** Dimensions 4 and 5. In dimensions 1 to 3 part 2 is impossible, because the groups are infinite and residually finite (in dimension 3 by J. Hempel and geometrization).

**Can it be put together from known results?** The two ingredients are known: groups of type F with (a), and the reflection group trick. Together they give (a) for a subgroup only, as Belegradek says. The new step is `closed-aspherical-manifold-generated-by-copies`. We do not see how to get it from the
literature in a page; no expert has been asked.

**Searched** on 2026-12-16: this graph, the web and arXiv by web search, and the list of citing papers in Semantic Scholar (nine entries, titles only). We found no earlier answer to the question, and no earlier closed aspherical manifold
without finite covers. M. Amir and N. Lazarovich, *Simple lattices in products of Davis complexes*, arXiv:2605.09493 (2026), say that all known finitely presented simple groups have cohomological dimension 2 or infinity; `pi_1(P)` is not claimed to be simple.

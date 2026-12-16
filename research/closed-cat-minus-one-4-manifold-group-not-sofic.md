---
rg: 2
id: closed-cat-minus-one-4-manifold-group-not-sofic
kind: claim
title: "Some closed 4-manifold with a locally CAT(-1) metric has a fundamental group that is not sofic, so not residually finite"
distinct_from:
  closed-aspherical-hyperbolic-nonsofic-manifolds: that gives closed aspherical manifolds with hyperbolic nonsofic group in every dimension from 4 on, without a metric; here the 4-manifold itself has curvature at most -1 in the sense of Alexandrov
  torsion-free-nonsofic-hyperbolic-group: that gives a locally CAT(-1) complex of dimension 2; here the space is a closed manifold
---

There is a closed PL 4-manifold `P` with a piecewise hyperbolic metric of curvature `<= -1` (locally CAT(-1)) such that `pi_1(P)` is not
sofic. In particular `pi_1(P)` is not residually finite. In dimension at most 3 this is impossible, since there every closed
manifold has a residually finite fundamental group (`closed-aspherical-hyperbolic-nonsofic-manifolds`, part 3).

Route: `closed-cat-minus-one-4-manifold-group-not-sofic-proof`.

**Meaning.** The question whether the fundamental group of a closed negatively curved manifold is always residually finite has the
answer no when negative curvature is understood in the metric sense of Alexandrov and Gromov. For Riemannian metrics of negative
sectional curvature it stays open, as far as searches on 2026-12-15 show.

**Credit.** The group comes from the locally CAT(-1) triangle complex of Sandhu and Thom, arXiv:2610.24836, a preprint that builds on
OpenAI's group. The closed manifold comes from `two-complex-cat-minus-one-closed-4-manifold-retract`.

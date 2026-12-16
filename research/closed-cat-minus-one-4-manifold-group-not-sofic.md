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

This rests on the preprint of Sandhu and Thom, arXiv:2610.24836.

Route: `closed-cat-minus-one-4-manifold-group-not-sofic-proof`.

**Meaning.** The question whether the fundamental group of a closed negatively curved manifold is always residually finite has the
answer no when negative curvature is understood in the metric sense of Alexandrov and Gromov. For Riemannian metrics of negative
sectional curvature it stays open, as far as searches on 2026-12-15 show.

**The metric in between.** The metric of `P` has constant curvature `-1` outside a subcomplex of dimension at most 2. So the group is not sofic although the metric is an ordinary Riemannian metric of constant curvature except on this
set. The singular set cannot always be removed: for almost every choice in the construction of Sandhu and Thom, `P` has no complete Riemannian metric of nonpositive curvature, and neither has any manifold homotopy equivalent to `P`
(`sandhu-thom-groups-not-nonpositive-riemannian`).

**Credit.** The group comes from the locally CAT(-1) triangle complex of Sandhu and Thom, arXiv:2610.24836, a preprint that builds on
OpenAI's group. The closed manifold comes from `two-complex-cat-minus-one-closed-4-manifold-retract`,
a strict version of a construction of M. Davis and L. Jones; for curvature `<= 0` see also B. Hu.

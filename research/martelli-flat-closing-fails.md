---
rg: 2
id: martelli-flat-closing-fails
kind: claim
title: "Flat closing fails: a compact locally CAT(0) space of dimension 4 whose group is not hyperbolic and contains no Z^2 (Martelli, citation)"
---

**Theorem** (Bruno Martelli, *A 4-dimensional pseudo-Anosov homeomorphism*, https://arxiv.org/abs/2511.10530, version 1 of 13 November 2025, Theorem 2). There is a compact locally CAT(0) space `Y` such that `pi_1(Y)` is not Gromov hyperbolic and does not contain `Z x Z`.

This answers Gromov's flat closing problem in the negative: a group that acts properly and cocompactly on a CAT(0) space can fail to be hyperbolic without containing `Z^2`.

**How it works.** Take the 4-dimensional fibre of a hyperbolic 5-manifold that fibres over the circle, and shrink each boundary component to a point. After a finite covering this is `Y`: a flat cone space of dimension 4, locally CAT(0), and not a manifold at the cone points.
The mapping torus of the shrunk fibre has a locally CAT(-1) metric, so its group is hyperbolic. It contains `pi_1(Y)`, so `pi_1(Y)` has no `Z^2`. That `pi_1(Y)` is not hyperbolic follows from the monodromy, by an argument of Italiano, Martelli and Migliorini that the paper cites.

**What it leaves open.** Among other cases, dimension two (`flat-closing-in-dimension-two`), and groups that act properly and cocompactly on CAT(0) cube complexes. Azuelos and Hagen (https://arxiv.org/abs/2608.01513, August 2026) call the
cubulated case unknown and prove flat closing for hierarchically hyperbolic groups.

---
rg: 2
id: curvature-jets-identify-closed-manifolds
kind: claim
artifacts: []
title: "For every dimension there is a number m such that conditions on the curvature tensor and its first m derivatives can express exactly those properties of closed manifolds that pass to finite covers"
distinct_from:
  curvature-identifies-closed-manifolds: that asks for the same with the curvature tensor alone, without derivatives, and is open.
---
**In plain words.** A finite cover of a space looks the same near every point as the space itself. So a condition that is checked point by point cannot hold on a space and fail on its finite covers. This is the only restriction. For example, there is a condition on the curvature and finitely many of its derivatives that a closed manifold can satisfy if and only if it is simply connected, and another one that only the standard sphere can satisfy.

All manifolds are closed, connected and smooth, of dimension `n >= 2`.

**Theorem.** *There is a number `m = m(n)` such that for every class `P` of `n`-manifolds, closed under diffeomorphisms, the following are equivalent.*
(i) *`P` contains with `M` all finite covers of `M`.*
(ii) *There is an open `O(n)`-invariant set `C` of lists `(R, ∇R, ..., ∇^m R)` such that `M` is in `P` if and only if `M` has a metric whose list lies in `C` at every point and in every orthonormal frame.*

*In particular, every `M` has a metric `g` such that every `N` with a metric whose lists are close enough to those of `g` is a finite cover of `M`.* The metrics on `N` are arbitrary, and nothing is assumed about its size.

Proof: `curvature-jets-identify-closed-manifolds-proof`. It is short and uses standard tools. The condition `C` is not explicit.

## Status

Proved by us, and read as correct by one independent reader (an AI, not a human expert). The reader's proposals for the wording were worked in after the reading.
We found no earlier source in about ten short web searches, read in excerpts, on 16 December 2026. *Not looked at:* MathSciNet, Google Scholar, and M. Gromov's *Partial Differential Relations*, where a remark of this kind could be found. Related results in print are named at the end of the proof.

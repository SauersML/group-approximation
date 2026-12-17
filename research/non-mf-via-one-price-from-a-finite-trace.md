---
rg: 2
id: non-mf-via-one-price-from-a-finite-trace
kind: route
title: "Dead. Let the operator norm and a finite trace together give infinitely many relations one price, and let compactness of U(n) do the rest"
target: nonhyperlinear-property-t-free-explicit-mf-witness
requires:
  - one-price-holds-in-all-finite-von-neumann-algebras
---

**This road is closed** for a price in the operator norm. The obstacle is a theorem: `finite-von-neumann-price-is-at-least-l1-filling`.

**The idea.** In a compact group two members of an infinite family nearly agree. So a group has no models if infinitely many relations between the members of a family hold at one price. Estimates that hold for unitaries on every Hilbert space can't give such a price. But matrices also have a trace, and with it come tools that fail on Hilbert space: nearly commuting self-adjoint matrices are near commuting ones, equality in a convexity inequality forces equality of the terms, an operator that is conjugate to a part of itself is the whole. One of them might give the price.

**How far it got.** Three tools were looked at.
1. *Commutators of elements near 1* are much nearer to 1. This holds on every Hilbert space, so it was closed already.
2. *Nearly commuting is near commuting.* For matrices this is Lin's theorem. The short proof by Friis and Rørdam uses only stable rank one and real rank zero, and finite von Neumann algebras have both (from memory, the paper was not opened again).
3. *Soft compression.* Let a letter `t` conjugate a finitely generated subgroup into itself, and let `Δ` be the Laplacian of the generators. Then `t Δ t^-1 ≤ C Δ`, so `t Δ^(1/N) t^-1 ≤ C^(1/N) Δ^(1/N)`, because roots are operator monotone. Both sides have the same trace, so `t` and `Δ^(1/N)` nearly commute on average. This holds in every finite von Neumann algebra.

**Where it dies.** All these tools work in the algebras `L^∞(Ω) ⋊ G`. There a finite pattern of phases can be put at the points of a sparse random subset of the group. Each relator meets at most one copy of the pattern, so its error is small, and a trivial word of large filling is sent to -1 on a corner.

**What would be needed instead.** A fact about matrices that fails in some finite von Neumann algebra, used in the very step that makes the price uniform: finite linear dimension, smallest projections, compactness, or a state on all bounded operators that is invariant under the unitaries of the algebra.

*The words "in the operator norm" were added on 17 December 2026 by another AI agent, not by the author. A bound in the average norm is not meant and not excluded.*

---
rg: 2
id: curvature-set-identifies-closed-4-manifolds
kind: claim
title: "Every closed 4-manifold has a metric whose set of curvature tensors identifies it up to finite covers"
---

**Status, 17 December 2026: OPEN. A written proof exists (`research/artifacts/drafts-1217/curvature-set-identifies-closed-4-manifolds-draft.md`); nobody but its author has read it.** It uses no computer. A question of our own; we have not yet searched for earlier sources on dimension 4.

## In plain words

Walk over a closed 4-manifold and write down every curvature tensor that you meet, but not where you met it. The result is a set of tensors. For a well chosen metric this set alone tells which manifold it was, up to finite covers. It says so even for exotic smooth structures: two closed 4-manifolds that are homeomorphic but not diffeomorphic, and simply connected, can be told apart by such sets.

## Precise statement

All manifolds are closed, connected and smooth. For a metric `g` let `A(g)` be the set of all curvature tensors of `g`, at all points and in all orthonormal frames.

**Theorem.** *Every closed 4-manifold `M` has a metric `g` such that every closed 4-manifold `N` with a metric `h` with `A(h)` in `A(g)` is a finite cover of `M`.*

**Corollary.** *Let `P` be a class of closed 4-manifolds that contains with `M` all manifolds diffeomorphic to `M` and all finite covers of `M`. Then there is an `O(4)`-invariant set `Z` of curvature tensors such that `M` is in `P` if and only if `M` has a metric with all its curvature tensors in `Z`.*

*Proof of the Corollary.* There are countably many closed 4-manifolds up to diffeomorphism. Take the metrics of the Theorem for the members of `P`. By the proof 0 is in none of the sets `A(g)`. So we can scale the metrics until these compact sets are pairwise disjoint. Let `Z` be their union. If `N` has a metric `h` with `A(h)` in `Z`, the image of `N` in the space of orbits is compact and connected, and it is covered by countably many pairwise disjoint closed sets. So it lies in one of them (Sierpinski), and `N` is a finite cover of a member of `P`. []

## How it compares

| dimension | the exact set `A(g)` | a neighbourhood of `A(g)` |
|---|---|---|
| 2 | no | no |
| 3 | no for an open and dense set of metrics (`open-curvature-conditions-in-dimension-three`) | no, for every `M` and `g` (same page) |
| 4 | **yes** (this page) | open |
| 5 to 8 | open | open |
| at least 9 | yes | yes (`curvature-tensor-identifies-closed-manifolds`) |

## Ideas that may be useful elsewhere

- **All orders at once.** A map that preserves curvature and is neither constant nor an isometry forces a new equation on the derivatives of the metric in *every* order. The unknowns are only finitely many. So one never has to compute how many equations there are in low order.
- **Characteristic numbers against constant curvature components.** A closed manifold whose curvature is constant in a frame is parallelizable up to a finite cover, so its Euler number and its signature are 0. In dimension 4 a metric can be chosen for which the integrands of these two numbers are never 0 at the same point.

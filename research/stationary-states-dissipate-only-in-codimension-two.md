---
rg: 2
id: stationary-states-dissipate-only-in-codimension-two
kind: claim
title: "A stationary state of a reversible spin system with uniform bounds on Z^d produces at most of order n^(d-2) entropy in a box of side n, so it is out of equilibrium only on a set of codimension two"
---

*17 December 2026. OPEN until a reader confirms it. A written proof exists: `research/artifacts/drafts-1217/stationary-states-dissipate-only-in-codimension-two-draft.md`. Nobody but its author, one AI agent, has read it. The statement is probably known to experts: it is what the argument of Holley and Stroock (1977) for
`d = 1, 2` leaves in higher dimensions. The author has not read their paper. One web search found no place where it is printed.*

## Statement

Finitely many spin values on `Z^d`, `d >= 2`. The energy has finite range and couplings bounded by one constant. The rates have finite range, are in detailed balance with the energy and lie between two constants `0 < c <= C`. Nothing is assumed about translation invariance. Let `μ` be stationary, and let `D_n` be its entropy production in a box
of side `n` (defined in the draft; `D_n = 0` for all `n` exactly if `μ` is a Gibbs measure).

> 1. `D_n <= A n^(d-2)` for all `n`, with `A` depending only on the dimension, the range, the number of spin values and the bounds.
> 2. For every `r` and every `δ > 0`, the conditional laws of the energy at single sites hold up to the error `δ` in the window of radius `r` around `x`, for all but `C r^d δ^(-2) (n+2r)^(d-2)` of the places `x` in the box. The error is measured in total variation, on average over the other spins of the window.

**In plain words.** A state that no longer changes in time, but is not in equilibrium, must be fed from outside. Through the surface of a box one can feed only so much. So such a state looks like equilibrium almost everywhere. In three dimensions the exceptional places are at most about as many as the points on a line.

## What it is good for

- It contains the theorem of Holley for translation invariant measures, and the same proof gives the theorem of Holley and Stroock in dimensions 1 and 2.
- For the open question `bounded-couplings-allow-stationary-without-gibbs` it says where to look, and why entropy alone cannot answer it: heat conduction obeys the same bound, with a profile that changes by order 1 over the distance `n`. For `d >= 3` a proof of "yes" needs a substitute for Liouville's theorem on bounded harmonic functions.

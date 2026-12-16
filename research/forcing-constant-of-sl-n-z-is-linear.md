---
rg: 2
id: forcing-constant-of-sl-n-z-is-linear
kind: claim
title: "For every k at least 3 the forcing constant of SL(k,Z) for trivial words of length n is at most a constant times n"
distinct_from:
  forcing-constant-is-area-in-dimension-two: "That computes the constant for two-dimensional groups. This is about lattices of higher rank."
artifacts:
  - notes/new-branches/only-two-reasons.md
---

**OPEN.** Sub-question of `haagerup-groups-without-broken-laws-are-sofic`.

**Exact statement.** Let `k >= 3`, and fix a finite presentation of `SL(k,Z)`. There is a constant `C` such that for every word `w` of length at most `n` that is trivial in `SL(k,Z)`, and for all permutations of a finite set in place of the generators, the share of points moved by `w` is at most `C n` times the largest share of points moved by a relator.

**Known.** It would follow if every almost-action of `SL(k,Z)` with error `e` at the relators were within a constant times `e` of an action. The corresponding statement for `Z^2` is false: there the constant grows like `n^2` (`forcing-constant-is-area-in-dimension-two`). For `L x Z`, with `L` an infinite, residually finite hyperbolic group with property (T), the constant is linear (`finite-models-fill-loops-below-the-dehn-function`).

**What it would mean.** For `k = 3` it gives a group in which finite models fill loops exponentially more cheaply than the group itself (`linear-forcing-constant-and-exponential-area`).

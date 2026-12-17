---
rg: 2
id: later-steps-cost-nothing-in-the-cores-proof
kind: route
title: "In a core the wound-up flow is almost a rotation, with a Lipschitz constant that does not depend on the number of turns; outside the cores the second field is close to the first"
target: later-steps-cost-nothing-in-the-cores
requires: []
---

Notation as in the claim. In a core `g_N` preserves `r` and `s`, sends `d/dr` and `d/df` to themselves, and sends `d/ds` to `d/ds + 2 pi N c d/df`. The good vectors at one point form a convex cone, so sums of good vectors are good. `Z` is good everywhere.

## Lemma 1

Let `X` and `X'` be the unit fields along `(G g_N)_* Z` and `(G g_N)_* Y`. The constants `A` and `L` do not depend on `N`; `A_N` may.

**(1)** On `G(C)`, in the coordinates `(r, f, s)`, `X` is the normalised field `d/df + (1/(2 pi N c)) d/ds`. So its Lipschitz constant there is at most `L`. At points of `G(C^k)` the field `X'` is the normalised `d/df + (1/(2 pi N c)) (d/ds + w)`, so `|X' - X| <= A M / N`. At all other points `|X' - X| <= A_N h`.

**(2)** So inside `G(C)` both flows change `r` and `s` with a speed of at most `A(1 + M)/N + A_N h`. If `N` is large and then `h` small, this makes less than `k/2` in the time `T`.

**(3)** Take a piece of an orbit of `X'` with `|t| <= T`. If it meets some `G(C^k)`, then by (2) the whole piece stays in `G(C)`, and so does the orbit of `X` with the same start. Gronwall's inequality with the constant `L` gives a distance of at most `(A M/N + A_N h) T exp(L T) <= d`.

**(4)** If it meets no `G(C^k)`, then `|X' - X| <= A_N h` along the whole piece. Gronwall's inequality with the Lipschitz constant of `X` on all of `E`, which depends on `N`, gives at most `d` if `h` is small enough. QED

*For a subordinate pattern.* `g'_(N')_* Z` is a field of good vectors for every `N'`. Outside the boxes it is `Z`. In the turning part it is a positive multiple of `Z` plus a non-negative multiple of the vector in the first condition. In the other parts it is a positive multiple of the vector in the second condition. So Lemma 1 holds for this field, with `N` and `h` independent of `N'`.

## Lemma 2

The orbits are the images of the fibres under `G g_N g'_(N')`. Follow one of them once around.

- Outside the turning parts of the boxes `b'` its length is at most a constant that does not depend on `N'`, because the isotopies there have bounded speed.
- A stretch in a turning part that contains no full turn also has bounded length.
- By assumption the fibre passes a turning part with `N' >= 2` turns.

A piece without a full turn contains no complete passage of that turning part. So it is shorter than two rounds, and by the first two points its length is bounded independently of `N'`. QED

## A remark on limits

By (1) and (4) the unit fields `X` and `X'` differ by at most `A M/N + A_N h` everywhere. So if infinitely many such steps can be made with small enough errors, the unit fields converge uniformly, and the limit flow has a continuous generating field.

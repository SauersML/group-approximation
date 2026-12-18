---
rg: 2
id: held-bodies-shorten-far-displacements
kind: claim
title: "A body held fixed in elastic space, of any shape, makes the displacement shorter at all distant points for every alpha >= -0.90616..., and for no smaller alpha; the force on it is at most four times its capacity"
artifacts: []
distinct_from:
  what-can-decide-elastic-boundedness: "That page shows the same for -0.90616... <= alpha <= 35.711.... This one removes the upper limit, by a bound for the force that holds for all shapes."
  elastic-fields-are-bounded-in-arbitrary-domains: "That page bounds elastic fields at every point, for alpha up to 27.63347.... This one is about distant points only."
---

**Status, 2026-12-18.** AI proof, AI review. The bounds may be known: the search for earlier work is still running, see the end of the page. One AI reader, asked by the author to look for an error, read both pages and finds them correct. A second AI reader, started by the author, finds the proof correct and corrected statement 4. Both did calculations of their own. Both took the quoted theorems (Alt, Caffarelli and Friedman; Gabriel; Lewis) as given. No human expert has read it, and nothing is formalized.

**In plain words.** Hold a body fixed inside elastic space and move everything far away by a vector `e`. Can the material somewhere be displaced by more than `e`? If it could, elastic fields would be unbounded in some domains; for nearly incompressible materials this is open. This page shows that no body, of whatever shape, can do it at distant points, however incompressible the material is. So the simplest kind of example doesn't exist for `α >= -0.90616...`. Below this value a thin needle is one.

## Statement

`Lu = -Δu - α∇div u` in `R^3`. For a compact set `S` let `h` be its harmonic potential, `h = 1` on `S`, and `cap S = ∫|∇h|^2`. Let `C_S(α)e` be the force on `S` when `S` is displaced by `e` in space at rest: `e·C_S(α)e = min ∫|∇w|^2 + α(div w)^2` over `w = e` on `S`. Let `|e| = 1`.

1. *For every compact `S` of positive capacity and every `α >= 0`: `cap S <= e·C_S(α)e <= 4 cap S`. The mean over all `e` is at most `(8/3) cap S`.*
2. *For every `α >= -(12-4√2)/7 = -0.90616...`, every compact set of positive capacity that is held fixed in space displaced by `e` makes the displacement shorter than `|e|` at all points far enough away. For `-1 < α < -(12-4√2)/7` a thin needle doesn't.*
3. *If `S` is convex, 4 can be replaced by 3, and the mean by `2 cap S`.*
4. *In the limit `α -> ∞` and for a flat set with `e` normal to it, `e·C_Se = 2 cap S`. If a flat disc is deformed smoothly, then `2 cap S - e·C_Se` is positive in second order, unless to first order the disc is only shifted or stays flat and normal to `e`. For a disc that is tilted it is positive.* The second order is given exactly.

Proof: `held-bodies-shorten-far-displacements-proof`.

## Why it is true

Take two harmonic functions outside `S` that are 0 on `S`: `η`, which tends to 1 at infinity, and `v`, which behaves like `e·x`. The field `u = η∇v - v∇η` has divergence 0, because both are harmonic. It is 0 on `S`, because both are 0 there. And it tends to `e`. So it is a possible displacement around `S`, for a body of any shape, and only its energy is left to bound. The energy depends on the slope of `v` up to multiples of `η`. This slope is at most 1, its value at infinity: where a harmonic function that is 0 on `S` changes its sign, the monotonicity formula of Alt, Caffarelli and Friedman says that it can't be steeper than it is far away.

## What it doesn't show

- *Nothing about points near the body.* Whether elastic fields are bounded in all domains stays open for `-0.90616... <= α < -0.85899...` and for `α > 27.63347...`.
- *Whether 4 can be replaced by 2.* `C_S <= ((2α+2)/(α+2)) cap S` would be sharp for flat sets. For ten clusters of balls the energy of the field `e - u`, by calculation, is below `2 cap S`. For flat sets across `e` it is equal to it.

## Paths

1. *The sharp constant.* Is `C_S <= ((2α+2)/(α+2)) cap S` for all `α >= 0`? With the field above it would be enough, for `α -> ∞`, that `∫|∇h×∇v|^2 <= (1/2) cap S` for every `S`. A search for bodies with a large factor, for `α = 10^6`: with 2, 4, 8 and 16 balls it found at most 1.58, 1.66, 1.72 and 1.77 times `cap S`, with flat sets as the best ones. With 2, 5 and 9 rings of 24 balls with a common axis, so rooms with narrow openings, tubes and plates, it found at most 1.83, 1.85 and 1.85 along the axis, with flat sets as the best ones, and 1.48, 1.56 and 1.61 across it, with long tubes. This is no proof. A reader calculated the force and the energy of the field for seven other arrangements of balls, and another one for spherical cups: neither went above `2 cap S`. Another way: multiply the coordinate of `S` along `e` by `t`, so that `t < 1` flattens it. In the limit `α -> ∞` the fields can be carried along with divergence 0, and for `D(t) = 2 cap - e·Ce` one finds that `tD'(t) >= D + 4∫(|∂_e w|^2 - |∂_e h|^2)`, `w` the elastic field with `w = e` on the set. For the unit ball the integral is `-2π/15`, so it has no fixed sign, but `D' = 22π/15`. It would be enough that `D' >= 0` for every `S`. For 75 ellipsoids a reader found `tD' >= 0.57 D`, by calculation.
2. *From far to near.* The elastic field with `u = 0` on `S` is the one of least energy, and `η∇v - v∇η` is nowhere longer than `e`. Can the two be compared at a given point?

## What was known

The monotonicity formula: H. W. Alt, L. A. Caffarelli and A. Friedman, *Variational problems with two phases and their free boundaries*, Trans. Amer. Math. Soc. 282 (1984), 431-461, Lemma 5.1; for functions that are only subharmonic see for example [arXiv:1801.01940](https://arxiv.org/abs/1801.01940), Proposition 1.1, and [arXiv:2506.13473](https://arxiv.org/abs/2506.13473), with a proof. That the level surfaces of `h` are convex for convex `S`: R. Gabriel, J. London Math. Soc. 32 (1957), 286-294, for Green's functions of convex regions, and J. Lewis, *Capacitary functions in convex rings*, Arch. Rational Mech. Anal. 66 (1977), 201-224; we know both from later papers that quote them.

The bound `cap S <= C_S` and trial fields for the force are old; for the limit `α -> ∞` see H. Weinberger, J. Fluid Mech. 52 (1972), 321-344, of which we know the abstract only. A sharper lower bound, from the charge of a conductor as trial force, is in J. Bławzdziewicz, E. Wajnryb, J. Given and J. Hubbard, Phys. Fluids 17 (2005), 033602. The known upper bounds that we found compare `S` with a larger body for which the force is known.

Searched on 18 December 2026: the web, with two questions. We found no upper bound for the force by the capacity. This is a first look and no finished search. For `α -> ∞` the matrix `C_S` is, up to a factor, the resistance of a body that moves slowly, and in that field the force and the capacity have often been compared. So bounds like those in statements 1 and 3 may be known. If they are, the source will be named here.

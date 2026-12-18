---
rg: 2
id: shrinking-edges-fluctuate-at-least-by-one-third-proof
kind: route
title: "Proof: the bend of the speed decides the exponent, and here the bend is that of a parabola"
target: shrinking-edges-fluctuate-at-least-by-one-third
requires: [the-bend-of-the-speed-decides-the-exponent]
---

Let `v` have a second derivative `-κ` at `u`, not 0. As `v` is concave, `κ > 0`, and `v'(u±h) = v'(u) ∓ κh + o(h)`. So the bend on each side of `u` is of the order `h^α` with `α = 1`, as part 1 of `the-bend-of-the-speed-decides-the-exponent` asks. Its lower bound is `Var h_T(0) >= T^(2/3-ε)` for every `ε > 0` and all large `T`. ∎

---
rg: 2
id: op-squarepeg-coils-of-a-shape
kind: claim
title: An arm whose late turns look like one closed curve with finitely many squares contains squares in every tail
---
**Setting.** Let `k: R -> C` be a 1-periodic parametrisation of a Jordan curve `K` that is locally monotone at every parameter and has only finitely many cyclic
squares (corners along `K` in their order round the square; see `op-squarepeg-mod2-count-lemma`). Let `z: [T, oo) -> C` be continuous. Suppose there are `tau_n -> oo` and similarities `sigma_n` of the plane
with

`sigma_n(z(tau_n + s)) -> k(s)` uniformly for `0 <= s <= 3`.

So at certain late moments three successive turns of the arm, enlarged, look like `K`. Nothing is assumed about the arm at other times.

**Statement.** For all large `n` there are `tau_n < t_0 < t_1 < t_2 < t_3 < tau_n + 3` with `t_3 < t_0 + 1` such that `z(t_0), z(t_1), z(t_2), z(t_3)` are the corners of a square, in their order round it.

**Example.** In addition to the setting, let `0` lie inside `K` and let `K` be star-shaped with respect to `0`, with `k(s)` on the ray of angle `2 pi s`, for instance an ellipse with half axes `a != b` and centre `0`, which has exactly one square. Let `rho(t) > 0` be continuous and strictly
decreasing to `0` with `rho(t + 1)/rho(t) -> 1`, such as `t^(-a)`, `1/log t` or `e^(-sqrt t)`. Then the arm `rho(t) k(t)` is simple, winds into `0`, and contains squares in every neighbourhood of `0`. So every
Jordan curve that contains such an arm has a square, also when the arm has infinite length and sweeps infinite area.

**Not covered.** Shapes `K` with infinitely many squares. The circle is one: its squares form a family that turns round with `K`, and the squares of a coil near it have to be found in another way (`op-squarepeg-tight-coils`).

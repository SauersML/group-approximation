---
rg: 2
id: op-squarepeg-small-fingers-proof
kind: route
title: Undo all but finitely many fingers; the square that must exist would join an undone finger to a kept one
target: op-squarepeg-small-fingers
requires: [op-squarepeg-liouville-regular, op-squarepeg-odd-spiral-has-no-square, op-squarepeg-spiral-loses-odd-count]
---
A square is given by its four corners; its size is its side, which is positive.

**Item 1. The radii.** Let `K = J_0 n B(x, rho)`, a compact set (`J_0` also denotes the image), and `P_m = {x} u {c_j : j > m}`, a compact set that does not contain `c_m`. All `c_j` and `x` are in `K`. For `delta > 0` let `S_m(delta)` be the set of squares such that every corner is within `delta` of `K`, one corner is within `delta` of `c_m`, and another corner is within `delta` of `P_m`.

*For every `m` there is `delta_m > 0` with `S_m(delta_m)` empty.* Otherwise there are squares `Q_i` in `S_m(delta_i)`, `delta_i -> 0`. They lie in a bounded set, and two of their corners have a distance at least `dist(c_m, P_m) - 2 delta_i`, which is bounded below. So a subsequence converges to a square of positive size. Its corners are on `K`. This contradicts (N).

Choose `r_m > 0` with `r_m <= min(delta_1, ..., delta_m)`, so small that the discs `D_m` are disjoint, do not contain `x`, and `r_m -> 0`. (The points `c_m` are distinct and accumulate only at `x`, so this is possible.)

**Item 1. The square.** Let `J` arise from `J_0` by fingers in these discs, and suppose that `J` contains no square. For `n >= 1` let `J_n(t) = J_0(t)` for `t` in `T_m`, `m >= n`, and `J_n(t) = J(t)` otherwise.

*`J_n` is a Jordan curve of finite length.* It is continuous: `J` and `J_0` agree at the ends of the `T_m`, and at `t_*`, the only point where infinitely many `T_m` can accumulate, because both are continuous there and agree at `t_*`. (If `T_m` accumulated at another parameter `s`, then `J_0(s)` would be the limit of points of `D_m`, that is `x`, so `s = t_*`.) It is injective: `J_n` is `J_0` outside `T_1 u ... u T_{n-1}` and `J` on
these intervals. `J` and `J_0` are injective. If `t` is in `T_m`, `m < n`, and `s` is outside `T_1 u ... u T_{n-1}`, then either `s` is in no `T_j`, and `J_n(s) = J(s) != J(t)`; or `s` is in `T_j` with `j >= n`, and `J_n(s)` is in `D_j`, `J_n(t)` in `D_m`, which are disjoint. Its length is at most the length of `J_0` plus the lengths of `n - 1` fingers.

By `op-squarepeg-liouville-regular`, items 1 and 2, `J_n` contains a square `Q_n`. As `J` contains none, `Q_n` has a corner that is not on `J`. This corner is on `J_0(T_{m'})` for some `m' = m'(n) >= n`, so in `D_{m'}`.

*`Q_n` shrinks to `x`.* `J_n -> J` uniformly, since the two curves differ only inside discs `D_m`, `m >= n`, whose diameters tend to `0`. If the sizes of the `Q_n` did not tend to `0`, a subsequence would converge to a square of positive size with corners on `J`. So the sizes tend to `0`. As one corner is in `D_{m'(n)}`, all corners tend to `x`.

So for large `n` all corners of `Q_n` are in the open disc of radius `rho` about `x`. By (N) they are not all on `J_0`. So some corner is on `J(T_m)`, in `D_m`, for some `m < n`; let `m` be the smallest index for which `D_m` contains a corner of `Q_n`; then `m < n`. Now

- every corner is within `delta_m` of `K`: it is on `J_0`, hence in `K`, or in a disc `D_j` with `j >= m`, and then within `r_j <= delta_m` of the point `c_j` of `K`;
- a corner is within `r_m <= delta_m` of `c_m`;
- another corner is in `D_{m'}`, `m' >= n > m`, so within `r_{m'} <= delta_m` of the point `c_{m'}` of `P_m`.

So `Q_n` belongs to `S_m(delta_m)`, which is empty. This contradiction proves item 1.

**Item 2.** (N) holds, since `J_0` coincides with `G` in the disc. For `kappa > 0` consider squares with every corner within `kappa |c|` of `G`, one corner within `kappa |c|` of `c`, and another within `kappa |c|` of `P = {0} u {mu^(-j) c : j >= 1}`. For small `kappa` there are none: two corners have a distance bounded below and above, so the squares have bounded size and lie in a bounded set, and as `kappa -> 0` a limit would be a square of positive size on the closed set `G`.
Fix such a `kappa`, also so small that the discs of radius `kappa |c_m|` about `c_m` are disjoint, lie in `|z| < rho` and do not contain `0`; for this `kappa <= |mu| - 1` and `2 kappa < 1 - 1/|mu|` are enough, since `|c_m| <= |c|/|mu|` and `|c| < rho`. So `kappa` depends only on `G`, `mu` and `c`. Multiplying by `mu^(-m)` we see that no square has every corner within `kappa |c_m|` of `G`, one corner within `kappa |c_m|` of `c_m` and another within `kappa |c_m|` of `P_m = {0} u {c_j : j > m}`. The proof of item 1 used only this property of the `delta_m`,
with `r_j <= delta_m` for `j >= m`. Here `delta_m = kappa |c_m|` and `r_j = kappa |c_j| <= kappa |c_m|`. So the same argument applies.

**Item 3.** `J_0` has finite length, by `op-squarepeg-spiral-loses-odd-count`, item 3. For `rho < 1` with `|c| < rho` it coincides with `G` in `|z| <= rho`, and `G` contains no square, by `op-squarepeg-odd-spiral-has-no-square`. `G` is closed and `mu G = G`. So item 2 applies. We also take `kappa` so small that the disc of radius `kappa |c|` about `c` meets `G` only in a diameter; by self-similarity the same holds for all `D_m`, so there is room for fingers on both sides of the edge.

*Not Liouville regular.* Let `f` be a continuous Liouville primitive of `J`. By Asano and Ike, *Liouville regular Jordan curves*, arXiv:2609.11598v3, Lemma 2.2, the restriction of `J` to a closed subarc is Liouville regular, and `f` minus a constant is a primitive for it. By Lemma 6.2 there, applied to a subarc that contains `[s_m, t_m]` in its interior, on an open interval on which `J` is a `C^1` embedding, `f(t) - f(s)` is the integral of `xi dx` along `J` from `s` to `t`. Take `s = s_m`, `t = t_m`, and let `r, phi` be polar coordinates about `c_m`. Integration by parts shows that the integral of `xi dx` from `s_m` to `t_m` differs from minus the integral of `(1/2) r^2 dphi` only by terms at the two ends, which are at most a constant times `|c_m|^2`, as all coordinates there are `O(|c_m|)`. Since `phi` is monotone,
the modulus of the integral of `(1/2) r^2 dphi` is at least `(1/2) (eta |c_m|)^2 2 pi |mu|^(2m) = pi eta^2 |c|^2 > 0`, because `|c_m| = |mu|^(-m) |c|`. So `|f(t_m) - f(s_m)|` is bounded below for large `m`. But `J(s_m)` and `J(t_m)` tend to `x`, so the intervals `T_m` shrink to `t_*`, `t_m - s_m -> 0`, and `f(t_m) - f(s_m) -> 0`, since `f` is uniformly continuous on compact sets. Contradiction. QED.

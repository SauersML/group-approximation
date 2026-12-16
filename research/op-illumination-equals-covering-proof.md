---
rg: 2
id: op-illumination-equals-covering-proof
kind: route
title: Each covering homothet gives one illuminating direction, and compactness turns illuminating directions into homothets
target: op-illumination-equals-covering
requires: []
---
Fix `q in int K`. For `x in ∂K` let `N(x)` be the set of nonzero `n` with `n·z <= n·x` for all `z in K`. For `n in N(x)`, `n·q < n·x`. Both numbers are finite: `q-x` illuminates `x` and all nearby boundary points, and `∂K` is compact; so `I(K)` is finite, and then `c(K)` is finite by the second half below.

**(0)** If `u·n < 0` for all `n in N(x)`, then `u` illuminates `x`. Otherwise the open ray `{x+tu : t>0}` misses `int K`, and a nonzero `n` separates them: `n·z <= n·(x+tu)` for all `z in int K`, hence for all `z in K`, and all `t > 0`. Letting `t -> 0` gives `n in N(x)`, and `z = x` gives `n·u >= 0`, a contradiction. (`N(x)` is not empty, so `u != 0`.)

**`I(K) <= c(K)`.** Let `K ⊆ ∪_{i=1}^m (t_i+λ_iK)`, `0 < λ_i < 1`, and `u_i = (1-λ_i)q - t_i`. Let `x in ∂K`, `x = t_i + λ_i z` with `z in K`, and `n in N(x)`. Then `n·x = n·t_i + λ_i n·z <= n·t_i + λ_i n·x`, so `n·t_i >= (1-λ_i) n·x > (1-λ_i) n·q`, that is `n·u_i < 0`. By (0), `u_i` illuminates `x`. (If some `u_i = 0`, no `x in ∂K` lies in the `i`-th homothet, and `u_i` can be dropped.)

**`c(K) <= I(K)`.** Let `u_1,...,u_m` illuminate `∂K`. If `x in K`, `t > 0` and `x+tu_i in int K`, then `x+su_i in int K` for `0 < s <= t`, since it lies on the segment from `x in K` to an interior point and is not `x` (as `u_i != 0`). So the sets `O_s = {x in K : x+su_i in int K for some i}` are relatively open in `K` and increase as `s` decreases to `0`. They cover `K`: boundary points by assumption, interior points trivially (`m >= 1` since `∂K` is not empty). As they are nested, compactness gives `K = O_s` for some `s > 0`, that is `K ⊆ ∪_i (int K - su_i)`. The open sets `q + λ(int K - q)`, `0 < λ < 1`, increase with `λ` and have union `int K`. So the open sets `U_λ = ∪_i (q + λ(int K - q) - su_i)` increase and cover `K`, and by compactness `K ⊆ U_λ` for one `λ < 1`. This is a covering by `m` translates of `λK`. ∎

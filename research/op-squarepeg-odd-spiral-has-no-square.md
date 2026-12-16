---
rg: 2
id: op-squarepeg-odd-spiral-has-no-square
kind: claim
title: The polygonal spiral that swallows an odd number of squares contains no square at all, in whatever order the corners come
artifacts: [research/artifacts/op-squarepeg/spiral_all_orders.py, research/artifacts/op-squarepeg/spiral_all_orders_independent.py]
---
**Setting.** As in `op-squarepeg-spiral-loses-odd-count`: `mu = 1 + 5i/12`, `nu = (-4 + 3i)/5`, `E_k = [mu^k, mu^(k+1)]` for `k` in `Z`, and `G` is the union of all `E_k`, all `nu E_k` and the point `0`. `G` is a simple arc through `0`, running from infinity to `0` and back to infinity, with `mu G = G`, of finite length in every disc.

**Statement.** No four points of `G` are the corners of a square of positive side.

**What it adds.** `op-squarepeg-spiral-loses-odd-count` excludes only squares whose corners come along `G` in their order round the square. Here the order is arbitrary.

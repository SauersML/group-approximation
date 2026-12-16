---
rg: 2
id: some-copying-price-has-exponent-above-one-proof
kind: route
title: "Take the exponent log_2 3"
target: some-copying-price-has-exponent-above-one
requires:
  - copying-exponents-above-one-occur
---

Take `r = log_2 3` in the required claim. It gives a group `G`, a finitely generated perfect subgroup `A` and a constant `C` with `N^r <= p(N) <= C N^r` for all `N >= 1`, where `p(N)` is the price defined in `geometry-forces-a-price-for-copying-groups`. So `p(N)` is finite for all `N`, and `log p(N) / log N` tends to `r > 1`. The group `A` is perfect and not trivial, since it maps onto an infinite simple group. Hence it is not abelian.

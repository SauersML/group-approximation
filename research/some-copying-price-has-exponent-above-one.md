---
rg: 2
id: some-copying-price-has-exponent-above-one
kind: claim
title: "There is a finitely generated nonabelian group inside some group whose price of copying is finite and has an exponent larger than 1"
distinct_from:
  every-exponent-is-a-copying-exponent: "That is about the numbers between 0 and 1. This asks whether an exponent can be larger than 1."
---

**ESTABLISHED** through `copying-exponents-above-one-occur`: the exponent `log_2 3` occurs, and every rational number above 1. This was a sub-question of `matrix-models-force-linear-copying-price`.

**Exact statement.** There are a group `G` and a finitely generated nonabelian subgroup `A` such that the price of copying `p(N)`, defined in `geometry-forces-a-price-for-copying-groups`, is finite for all `N` and `log p(N) / log N` tends to a number larger than 1.

**Known.** If `A` can shift a copy of itself away inside itself, again and again, the exponent is at most 1 (`copying-prices-multiply`, item 7). So `A` must be unable to do this.

**What it means.** Copying `N` times can cost more than doing the thing `N` times one after the other.

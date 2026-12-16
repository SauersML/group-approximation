---
rg: 2
id: brennan-conjecture-on-conformal-maps
kind: claim
title: "The derivative of a conformal map from a plane domain onto the disk has an integrable power s for every s between 4/3 and 4 (OpenAI)"
---
**ESTABLISHED (literature import)** by `brennan-conjecture-on-conformal-maps-via-openai`. The theorem is due to
OpenAI, [*Brennan's conjecture and sharp inverse-square integral means*](https://github.com/openai/math/tree/main/preprints/Brennans-conjecture-and-sharp-inverse-square-integral-means-September-24-2026), 24 September 2026.

A related result is in OpenAI, [*A strict inverse-first-power bound for univalent functions*](https://github.com/openai/math/tree/main/preprints/A-strict-inverse-first-power-bound-for-univalent-functions-September-24-2026), 24 September 2026.

**In plain words.** One can map every plane region without holes, except the whole plane, onto a round disk so that angles are kept. Near a ragged edge the map can stretch distances very much. This theorem says how much at most, on average.

**Statement.** Let `W` be a simply connected domain in the plane whose boundary in the Riemann sphere has at least two points, `D` the unit disk, and `f: W -> D` a conformal bijection. Then the integral of `|f'|^s` over `W` is finite for every `s` with `4/3 < s < 4`.

The interval cannot be larger: for the plane without a half-line the integral is infinite for `s = 4/3` and for `s = 4`.

The second paper: let `h` run through the injective holomorphic maps from `D` onto bounded domains, and take the mean of `1/|h'|` over the circle of radius `r`. Kraetzer had predicted from experiments that the best general bound for its growth is `(1 - r)^(-1/4)`, up to smaller powers. The true exponent is less than `1/4`.

**History, as told in the paper.** Brennan stated the conjecture in 1978 and had the integral for some `s` beyond `3`. Bertilsson's thesis reports the range up to `3.421`. Pommerenke developed the approach by means over circles. For the power `-2` the bounds for the exponent were `1.218` (Hedenmalm and Shimorin) and `1.206` (Sola), where `1` is right; for the power `-1` they were `0.403` and `0.388`. Carleson and Makarov had the sharp exponent for means of very negative powers of the
derivative. Special classes of maps were treated by Aleman and Kouroupis, by Zheng and by Jin.

**What it gives us.** No page here depends on it yet.

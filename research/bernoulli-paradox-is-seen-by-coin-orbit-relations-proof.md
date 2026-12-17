---
rg: 2
id: bernoulli-paradox-is-seen-by-coin-orbit-relations-proof
kind: route
title: Pull the paradox back to a coin, and pay for the coin with the gap, which can be made as large as one likes
target: bernoulli-paradox-is-seen-by-coin-orbit-relations
requires:
  - bernoulli-entropy-or-paradox
---
**Bundles and extensions.** Let `G` act freely on `Y` with orbit relation `R`. If `Z` is a bundle over `R`, then `G` acts on its total space by `g(y, z) = (gy, z)`, since the fibres over `y` and `gy` are the same. Conversely, an extension of `Y` by an action of `G` gives a bundle: identify the fibre over `y` with the fibre over `gy` by `g`, which is unambiguous because the action is
free. The bundle `B_h^R` corresponds to `Y x B_h`: identify `x` in `A^[y]` with the function `k -> x(k^(-1) y)` on `G`. Products over `Y` correspond to products over `Y`. In particular `B_h^R` depends only on `h`, by Seward's theorem for `B_h`.

**First inequality.** If `B_h = B_h' x Z` over `G`, then `Y x B_h = (Y x B_h') x_Y (Y x Z)`, so `B_h^R = B_h'^R x_Y (Y x Z)` for `R = R_c`.

**Second inequality.** Let `Y = B_c` and `R = R_c`, and let `B_h^R = B_h'^R x_Y Z` with `a = h' - h > 0`; we may take `h'` finite, since `B_oo^R` has every `B_k^R` as a factor in such a product. As in the proof of `bernoulli-entropy-or-paradox` (Gap), induction gives `B_h^R = B_(h+na)^R x_Y Z^n` for all `n >= 1`, where `Z^n` is the `n`-fold product over `Y`. Choose `n` with `na > c`. The total spaces are

    B_(c+h) = Y x B_h = (Y x B_(h+na)) x_Y Z^n = B_(h+na) x W,

where `W` is the total space of `Z^n`, an action of `G`; the last step holds because `Y x B_(h+na)` is a plain product. And `h + na > h + c`. So `G` has a paradox at height `h + c`, that is `h_0(G) <= h + c`. Take the infimum over `h`.

**Consequences.** If `h_0(G)` is finite, so is `h_0(R_c)` for every `c`; if `h_0(R_c)` is finite for one `c`, so is `h_0(G)`. An isomorphism of relations carries bundles to bundles and `B_h^R` to `B_h^(R')`. So under the hypothesis of the corollary `h_0(G) <= h_0(R_c) + c = h_0(R'_c') + c <= h_0(G') + c` with `c` as small as we like, and the same with `G` and `G'` exchanged. An
additive entropy exists if and only if `h_0` is infinite, by item 1 of `bernoulli-entropy-or-paradox`. []

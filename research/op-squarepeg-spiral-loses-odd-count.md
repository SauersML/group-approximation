---
rg: 2
id: op-squarepeg-spiral-loses-odd-count
kind: claim
title: For an explicit curve of finite length with one spiral point every tame approximation loses an odd number of squares in the limit
artifacts: [research/artifacts/op-squarepeg/spiral_germ_exact.py]
---
**The arc.** Identify the plane with `C`. Let `mu = 1 + 5i/12` (`|mu| = 13/12`), `nu = (-4 + 3i)/5` (`|nu| = 1`),
`E_k = [mu^k, mu^(k+1)]` for `k` in `Z`, `alpha` the union of all `E_k`, and `G = alpha u {0} u nu alpha`. The arc `alpha` meets
every circle `|z| = r > 0` in exactly one point `a(r)`, so `G` meets it in the two points `a(r), nu a(r)`, and `G` is a
simple arc through `0`, polygonal except at `0`, with `mu G = G`. Let `G'` be the simple arc in which the part
`G` in `|z| <= 1` is replaced by the chord `[1, nu]`.

**Statement.** *Cyclic squares* are inscribed squares whose corners appear along the curve in their order round the
square; `I_e` is the mod 2 count of those of size `> e` from `op-squarepeg-mod2-count-lemma`.

1. `G` has no cyclic square.
2. `G'` has exactly three cyclic squares with a corner on the chord `[1, nu]`, and all three are transverse.
3. Let `J` be any Jordan curve that consists of the part of `G` in `|z| <= 1` and a polygon from `nu` to `1` in `|z| >= 1`.
   Then `J` has finite length and is locally monotone except at the point `0`; it has no small cyclic squares; and
   `I_e(J) = 0` for all small `e > 0`, although `I_e = 1` for all small `e` when a curve is locally monotone everywhere.
   So if locally monotone Jordan curves `c_n` (for example polygons, or smooth curves with
   non-zero derivative) converge uniformly to `J`, then
   for every small `e > 0` and all large `n` the curve `c_n` has an odd number (with multiplicity) of cyclic squares
   of size `<= e`, and an even number of the others. An odd number of squares is lost in the limit. For the polygons
   obtained from `J` by cutting off the tip with the chord `mu^(-k)[1, nu]`, the squares of size `<= e` are exactly
   three, and they shrink to the point `0` as `k` grows.

**Meaning.** `J` does contain a square, by the theorem of Asano and Ike for curves of finite length
(`op-squarepeg-liouville-regular`). But the parity argument that proves the smooth case gives nothing for `J`: the
odd count of the approximations can disappear in the limit, already for curves of finite length with one bad
point. So a proof of the full conjecture needs more than a mod 2 count of squares and local estimates that keep
them from shrinking. (`J` may still have a cyclic square; whether some Jordan
curve has none is open.)

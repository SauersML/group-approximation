---
rg: 2
id: large-centralizers-lower-the-critical-density-proof
kind: route
title: First two generators generate the random group, so the element they centralize becomes central; then the smaller quotient dies
target: large-centralizers-lower-the-critical-density
requires:
  - words-that-normally-generate-random-groups
---

**Theorem 1.** This is the upper half of Tsai's theorem, https://arxiv.org/abs/2111.08958, for relators of one odd length. Directly: let `x` be a letter that is not in `D`. There are `2r(2r-1)^(l-2)` words `t` in `D` of length `l-1`, and `xt` is a reduced word of length `l`. So a random relator has this form with probability `(2r-1)^l q^(-l)` up to a constant factor, and some relator has it with
probability tending to `1`, if `d > 1 - log(2r-1)/log q`. Then `x = t^-1` in `Q` lies in the image of `D`. This holds for all `x` at once. So `D` maps onto `Q`, and onto `Q/N`. What `D` centralizes or normalizes modulo `N` is centralized or normalized by the image of `D`, that is, by all of `Q/N`.

**Theorem 2.** Write `N_w` for the normal closure of `w`, `N'` for the normal closure of `a^4` and `b^5`, and `z` for the image of `a^4`. So `F/N' = Z/4 * Z/5 * Z`, and `N_w ⊂ N'`. Put `d_0 = 1 - η(N')`.

*Below `d_0`.* `Q/N'` is a quotient of `Q/N_w`. It is infinite with probability tending to `1` for `d < d_0`, by Theorem 2 of the prerequisite, since `F/N'` is a non-elementary free product of a free group and finite groups. From now on let `d > d_0`.

*The number `d_0`.* Let `ρ` be the spectral radius of the simple random walk on `F/N'` with the steps `a^(±1), b^(±1), c^(±1)`. By the formula for free products (W. Woess, *Random walks on infinite graphs and groups*, Section 9.C), `ρ = min_(t>0) Φ(t)/t`, where `Φ(t) = 1 + Σ_i (Φ_i(t/3) - 1)`, the sum is over the three factors, and `Φ_i` is given by
`Φ_i(s G_i(s)) = G_i(s)` with `G_i` the Green function of the simple walk on the factor: `(1/n) Σ_k 1/(1 - s cos(2πk/n))` for `Z/n`, and `(1 - s^2)^(-1/2)` for `Z`. By Grigorchuk's formula `6ρ = 5^η + 5^(1-η)`. Numerically `d_0 = 0.35743`. In particular `d_0 > 1 - log 3/log 5 = 0.31739...`. For this inequality one value is enough: `ρ` is a minimum, so each `Φ(t)/t` bounds `ρ` from above and `d_0` from below, for example at `t = 3.13`.

*Simple quotients, as said in the claim.* If `F/N` is infinite, simple and not amenable, a random relator is trivial in it with probability `q^((η(N)-1)l + o(l))`, which tends to `0`. A relator that is not trivial in it kills it.

*Step 1.* The subgroup `D = ⟨a, b⟩` centralizes `a^4` modulo `N_w`, and `d > 1 - log 3/log 5`. By Theorem 1, `z` is central in `T = Q/N_w` with probability tending to `1`.

*Step 2.* `T/⟨z⟩` is `Q` modulo the image of `N'`. Since `d > 1 - η(N')`, the group `N'` maps onto `Q` with probability tending to `1`, by Theorem 1 of the prerequisite. So `T = ⟨z⟩` is cyclic.

*Step 3.* `F/[F,F]` is amenable, so `η([F,F]) = 1`, and by the same theorem `[F,F]` maps onto `Q` for every `d > 0`, with probability tending to `1`. So `Q` is perfect, and so is `T`. A perfect cyclic group is trivial. So `N_w` maps onto `Q`.

*The strict inequality.* The group `F/N_w` is the free product of `⟨a, b | a^4 = b^5⟩` and `⟨c⟩`. In it `z` has infinite order, and `z` and `c z c^-1` lie in different conjugates of the first factor, so they generate a free group of rank two. It lies in `N'/N_w`, which is therefore not amenable. By Kesten, *Symmetric random walks
on groups*, Trans. AMS 92 (1959) 336--354, Theorem 2, the spectral radius of `F/N_w` is strictly smaller than that of `F/N'`. The spectral radius determines `η >= 1/2` by Grigorchuk's formula and increases with it. So `η(N_w) < η(N')`, that is, `1 - η(N_w) > d_0`.

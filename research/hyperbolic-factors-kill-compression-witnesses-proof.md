---
rg: 2
id: hyperbolic-factors-kill-compression-witnesses-proof
kind: route
title: Apply the solid normalization theorem to elements that centralize the compressed group
target: hyperbolic-factors-kill-compression-witnesses
requires:
  - solid-algebras-normalize-kazhdan-commutants
  - hyperbolic-group-factors-are-hereditarily-solid
---

`N` is hereditarily solid by `hyperbolic-group-factors-are-hereditarily-solid`. Write `B = rho(H)' cap N`.

**1.** Since `c` centralizes `H`, `rho(c) in B`. By Theorem A of `solid-algebras-normalize-kazhdan-commutants`,
`rho(t c t^-1) = rho(t) rho(c) rho(t)* in B`. So `rho` kills `[t c t^-1, h]` for every `h in H`. If `t c t^-1` does not centralize
`H`, one of these elements is nontrivial. If `L` is simple, a homomorphism with nontrivial kernel is trivial.

**2.** Let `L = G *_H G` with factors `G_1`, `G_2`, and write `g_i` for the copy of `g in G` in `G_i`. For `h in H` we have `h_1 = h_2`, and
we write `h`. Since `t h t^-1 in H`, `t_1 h t_1^-1 = t_2 h t_2^-1`. So `c = t_1^-1 t_2` centralizes `H`:

```text
c h c^-1 = t_1^-1 (t_2 h t_2^-1) t_1 = t_1^-1 (t_1 h t_1^-1) t_1 = h .
```

Also `t_1 H t_1^-1 <= H` in `L`. By item 1 with `t_1` in place of `t`, every `rho : L -> U(N)` kills `[t_1 c t_1^-1, h] = [t_2 t_1^-1, h]` for all
`h in H`. Choose `h in H` outside `t H t^-1`, and put `g = t^-1 h t`. Then `g in G` and `g not in H`. If `t_2 t_1^-1` commuted with `h`,
then `t_1^-1 h t_1 = t_2^-1 h t_2`, that is `g_1 = g_2`. By the normal form theorem `G_1 cap G_2 = H` in `L`, so `g in H`, a
contradiction. So `[t_2 t_1^-1, h]` is a nontrivial element killed by every `rho`.

In Corollary C of arXiv:2609.37761v2, `H` is Kazhdan, infranormal and not normal in `G`. The elements `t` with `t H t^-1 <= H` generate
`G`. If each of them normalized `H`, then `H` would be normal. So some `t` has `t H t^-1 < H` strictly.

**3.** This is Theorem B of `solid-algebras-normalize-kazhdan-commutants`.

**The section "What is left open".** This part is not used in items 1 to 3. Suppose all `Gamma_n` are hyperlinear. Then each
`M_(k_n)(L(Gamma_n))` embeds trace-preservingly in a tracial ultraproduct of matrix algebras. An injective homomorphism of
the countable group `G *_H G` into the unitary group of the ultraproduct of the `M_(k_n)(L(Gamma_n))` gives, for every finite set `F` in the
group and `eps > 0`, an `n` and unitaries over `L(Gamma_n)` that are multiplicative on `F` up to `eps` and keep the nontrivial elements of
`F` at distance bounded below by constants that depend only on the elements. Approximating these unitaries by unitary matrices gives
an injective homomorphism into the unitary group of a tracial ultraproduct of matrix algebras. So `G *_H G` is hyperlinear, which
contradicts arXiv:2609.37761v2, Corollary C. Hence some `Gamma_n` is not hyperlinear. The case of `Gamma_1 x Gamma_2` is the same, because the
direct product of two hyperlinear groups is hyperlinear. `QED`

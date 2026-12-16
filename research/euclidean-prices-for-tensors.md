---
rg: 2
id: euclidean-prices-for-tensors
kind: claim
title: "Over every field, tensors with indices placed in a real Hilbert space have compatible prices, logarithms of spectral points up to scale, for which a bit shared by finitely many sites costs the mean width of their convex hull (OpenAI)"
---

**ESTABLISHED (literature import)** by `euclidean-prices-for-tensors-citation`. The result is OpenAI's, not ours.

**Terms.** A spectral point on a finite set of two or more sites gives every tensor `T`, with its indices at these sites, a number `F(T) >= 0` that does not increase under linear maps at the sites, is multiplicative for tensor products and additive for direct sums, with `F(0) = 0` and `F(1) = 1`. A price is a positive multiple of `log_2 F(T)`, with `log_2 0 = -infinity`. For a finite nonempty set `S` of sites and `q >= 1` let `Delta_S(q)` be the sum over `j = 1, ..., q` of the tensor products of `e_j` over all sites of `S`. Let

    W(S) = sqrt(2 pi) E max over s in S of <g, s>,

where `g` is a standard Gaussian vector in the span of `S`. This is the mean width of the convex hull of `S`, scaled so that a segment has its length.

**Theorem (Euclidean prices).** Let `k` be any field and `K` any real Hilbert space. There is a compatible assignment `H(T; x)` to every tensor `T` over `k` and every placement `x = (x_1, ..., x_r)` of its indices in `K` such that:

1. `H(Delta_S(q)) = W(S) log_2 q` for every nonempty finite subset `S` of `K` and every integer `q >= 1`. In particular `Delta_S(2)` for `S = {u, v}` costs `|u - v|`.
2. For every finite subset `S` of `K` of positive diameter there is a spectral point `F_S` with `H(T; x) = W(S) log_2 F_S(T)` for every tensor placed in `S`. Here the indices at each site are grouped, and a one-dimensional factor is added at each unused site. Compatible means that enlarging `S` does not change `H(T; x)`.
3. For `T` not 0, `H(T; x)` depends on `x` only through the distances `|x_i - x_j|`, and `H(T; cx) = c H(T; x)` for `c >= 0`.

**Theorem (spectral flats).** Over every field there is a spectral flat of every positive finite dimension `d`: a copy of `R^d` with compatible spectral prices for which `Delta_S(2)`, `S = {u, v}`, costs `|u - v|`.

Source: OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*, 24 November 2026, https://github.com/openai/math/tree/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026

---
rg: 2
id: ordinary-double-point-volume-gap-holds
kind: claim
title: A singular complex klt germ of dimension n at least two with zero boundary has normalized volume at most 2(n-1)^n, with equality exactly for the ordinary double point (OpenAI)
---

**ESTABLISHED (literature import)** by `ordinary-double-point-volume-gap-holds-citation`. The result is OpenAI's, not ours.

Let `x` be a closed point of a normal complex algebraic variety `X` of dimension `n` that is Kawamata log terminal near `x`, with zero boundary. The *normalized volume* of `x` is the infimum of `A(v)^n vol(v)` over all valuations `v` centred at `x`. Here
`A(v)` is the log discrepancy, and `vol(v)` is the limit, as `t` tends to infinity, of `n!/t^n` times the colength of the ideal of all functions `f` with `v(f) >= t`. The largest possible value is `n^n`, and it is attained exactly at smooth points (Liu and Xu 2019).

**Theorem.** Let `n >= 2` and let `x` be a singular point. Then the normalized volume of `x` is at most `2 (n-1)^n`. Equality holds if and only if the germ is analytically isomorphic to `z_0^2 + ... + z_n^2 = 0` in `C^(n+1)`.

**Corollary.** Let `V` be a K-semistable `Q`-Fano variety of dimension `n >= 2`. If `V` is singular, then `(-K_V)^n <= 2 ((n^2 - 1)/n)^n`, which is less than `2 n^n`. If `V` is not isomorphic to `P^n`, then `(-K_V)^n <= 2 n^n`, with equality exactly for the
smooth quadric in `P^(n+1)` and for `P^1 x P^(n-1)`.

**What it gives us.**

- *A numerical test for smoothness* (one line): a point as above with normalized volume greater than `2 (n-1)^n` is smooth, since a singular one has at most this value.

**What it does not say.** The bound for singular `V` in the corollary is not claimed to be sharp. Pairs with a nonzero boundary are not treated.

Source: OpenAI, *The ordinary double point gap in every dimension*, 24 September 2026, https://github.com/openai/math/tree/main/preprints/The-ordinary-double-point-gap-in-every-dimension-September-24-2026

Source: OpenAI, *The normalized-volume gap in dimension four*, 24 September 2026, https://github.com/openai/math/tree/main/preprints/The-normalized-volume-gap-in-dimension-four-September-24-2026

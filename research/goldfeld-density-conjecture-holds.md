---
rg: 2
id: goldfeld-density-conjecture-holds
kind: claim
title: "For every elliptic curve over Q half of the quadratic twists have analytic rank 0 and half have analytic rank 1 (OpenAI)"
---

**ESTABLISHED (literature import)** by `goldfeld-density-conjecture-holds-citation`. The result is OpenAI's, not ours.

Let `E` be an elliptic curve over `Q`, `a(E)` the order of vanishing of `L(E,s)` at `s = 1`, and `r(E)` the rank of `E(Q)`.

**Theorem (density).** For `j = 0` and for `j = 1`: among the squarefree integers `d`, positive or negative, with `|d| <= X`, the share of those for which the quadratic twist `E^(d)` has `a(E^(d)) = j` tends to `1/2` as `X` tends to infinity. For a set of `d` of density one `a(E^(d)) = r(E^(d))` and the
Tate--Shafarevich group of `E^(d)` is finite.

**Theorem (2-converse).** If the full `2`-power Selmer group of `E` over `Q` has corank `c` equal to 0 or 1, then `a(E) = r(E) = c`, and the Tate--Shafarevich group of `E` is finite.

**What it gives us.**

- For every `E` infinitely many twists have a group of rational points of rank 1, and infinitely many a finite one: each of the two sets has density `1/2` by the first theorem.

**What it does not say.** Twists of analytic rank 2 or more have density zero; it is not said that there are none. The statement on the mean of the analytic ranks is in another paper of OpenAI.

Source: OpenAI, *Goldfeld's analytic density conjecture and the 2-converse for elliptic curves*, 7 October 2026, https://github.com/openai/math/tree/main/preprints/Goldfelds-analytic-density-conjecture-and-the-2-converse-for-elliptic-curves-October-7-2026

---
rg: 2
id: sunflower-conjecture-holds
kind: claim
title: A family of more than B_r^k sets of size at most k contains r sets with the same pairwise intersections (OpenAI)
---

**ESTABLISHED (literature import)** by `sunflower-conjecture-holds-citation`. The result is OpenAI's, not ours.

Call `r` sets an `r`-sunflower if every two of them have the same intersection. For every `r >= 3` there is a constant `B_r` such that for all `k >= 1` every family of more
than `B_r^k` distinct sets of size at most `k` contains an `r`-sunflower. With an absolute constant `C` one may take `B_r = 2^(C H^4 L^(5/2))`, where `H = log_2(2r)` and `L = log_2(2H)`.

**What it gives us.**

- A tool for finite subsets of infinite groups, where the size of the ambient set never enters. If `S` is a finite subset of a group with `|S| = k`, then among more than `B_r^k`
  different translates `gS` there are `r` that share one common core and are disjoint outside it.
- For a fixed number `r` of petals it improves the bound `k! (r-1)^k` of Erdos and Rado for all large `k`.

**What it does not say.** The bound depends on `r` faster than any fixed power of `r`, so for many petals and small sets the old bound can be better. Erdos and Rado suggested in 1960 a base that is linear in `r`; the paper says that this stays open.

Source: OpenAI, *An exponential bound for sunflowers*, 24 November 2026, https://github.com/openai/math/tree/main/preprints/An-exponential-bound-for-sunflowers-November-24-2026

---
rg: 2
id: yes-no-game-with-few-questions-and-visible-gap
kind: claim
title: Some yes/no game with at most 1000 questions has a gap of at least 1/1000 between infinite and finite entanglement
distinct_from:
  infinity-needs-4-to-214-yes-no-questions: that has few questions and no useful bound on the gap.
  explicit-commuting-operator-separating-game: that has a large gap and an enormous number of questions.
---

**Open.** The number 1000 is a choice; the point is that both numbers are of ordinary size.

## Statement

There are `n ≤ 1000` and real numbers `b_i`, `r_ij` with `Σ|b_i| + Σ_{i<j}|r_ij| = 1` such that `v_inf - v_fin ≥ 1/1000`, with `v_fin` and `v_inf` as in `yes-no-games-tame-graphs-are-minor-closed`.

## What is known

- A constant gap with an enormous number of questions exists. Cleve, Culf and Taller, arXiv:2607.06876, Corollary 6.15, show that `v_fin` cannot be computed even up to a fixed error; since `v_inf` has computable upper bounds that converge to it, the two values differ by a fixed amount for some games.
- With eight questions there is a gap (Gao, Yu and Zhi, `infinity-needs-5-to-8-yes-no-questions`), but the paper gives no number for it. With 214 questions J. Wang's polynomial gives an explicit game with an extremely small gap (`infinity-needs-4-to-214-yes-no-questions`).
- With 2035 questions and all payments `1` or `-1` there is an explicit game with a gap of at least `10^-900`, which is `10^-904` in the normalization above (`explicit-gap-for-linear-systems-from-2v`).

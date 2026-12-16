---
rg: 2
id: two-elementary-stein-complex-is-simply-connected-citation
kind: route
title: Import Zaremsky's Proposition 4.4 with the connectivity bound of Belk and Zaremsky
target: two-elementary-stein-complex-is-simply-connected
requires: []
---

Citation import. Zaremsky, [arXiv:2405.18354v2](https://arxiv.org/abs/2405.18354v2), Proposition 4.4 and the paragraph before
it, with Belk--Zaremsky, [arXiv:2001.04579v2](https://arxiv.org/abs/2001.04579v2), Lemma 7.2, Corollary 7.8 and Proposition
7.9. Read from source 2026-12-15.

**The argument in short.**
1. `X_m` is simply connected for `m >= 21`. The full Stein complex is contractible (Belk--Zaremsky, Proposition 5.6). Passing
   from rank `<= m` to rank `<= m+1` attaches cones over descending links. The descending link of a vertex of rank `r` is at
   least `min(ν(r/2) - 2, log_2(r/2) - 2)`-connected, with `ν(r) = ⌊(r-2)/3⌋`. For `r >= 22` this is at least `1`. The bound
   depends on `r` only.
2. `X_m` is obtained from `X_m(2)` by attaching the realizations `|[v,w]|` of the elementary intervals `[v,w]` that are not
   2-elementary for any representative of `v`, in the order of increasing length. Fix one representative of `v`. Each is
   attached along the suspension of the open interval `|(v,w)|`. This open interval is nonempty and connected: every element
   lies above some vertex obtained from `v` by one simple split, and two such vertices have a join in `(v,w)`, because the
   join is given by a forest with at most 2 colors, so it is not `w`. So each step attaches a contractible complex along a
   simply connected one, and the fundamental group does not change.

**The connectivity that is used.** Lemma 7.2 of Belk--Zaremsky says that the complex `VE_m` of very elementary merges is `(ν(m)-1)`-connected. We
could not follow two steps of the published proof; `twisted-bt-type-fn-interval-filtration-proof`, Step 1, gives another
proof with the same bound.

---
rg: 2
id: gap-subgroup-shift-not-wc-in-finite-actions
kind: claim
title: If finite quotients cannot separate H from a larger subgroup of Q and H has a uniform gap in finite Q-sets, the shift on {0,1}^(Q/H) is not weakly contained in finite actions; example SL(3,Z) with a dense free subgroup
distinct_from:
  dense-gap-subgroup-of-stable-group-gives-nonsofic: that assumes Q flexibly stable and H dense, and concludes that the shift and the double are not sofic; here item 1 needs no stability, H need not be dense, and the wreath product is added.
  sl6z-has-nonsofic-doubles-and-mixing-actions: that is the application to SL(d,Z) for d >= 6, given Thom's preprint; items 1 and 4 here hold for SL(3,Z) without it.
  hnn-over-noncongruence-kernel-is-nonsofic: that builds a nonsofic HNN extension of Q x A from a Kazhdan subgroup that is not closed; this is about actions of Q and a wreath product.
  coordinate-action-not-sofic: that says that one specific action on a set of cosets is not sofic, from the work of Kun and Thom on infranormal Kazhdan subgroups, without stability; this is about p.m.p. shifts and weak containment, and H need not be infranormal or Kazhdan.
---

**Definitions.** `Q` is a countably infinite group and `H` a subgroup.

- *Not closed*: some `m` in `Q` outside `H` lies in `HK` for every normal subgroup `K` of finite index in `Q`.
- *Uniform gap*: there are a finite subset `S` of `H` and `k > 0` such that for every finite `Q`-set `V` and every function `f` on `V`, the distance in `l^2(V)` from `f` to the `H`-invariant functions is at most `(1/k) max over s in S of |s.f - f|`. This holds if `H` has property (T).
- *Weakly contained in finite actions*, for a p.m.p. action of `Q` on `(Y,nu)`: for every finite `F` in `Q`, every finite Borel partition `P : Y -> C` and every `eps > 0` there are an action of `Q` on a finite set `V` and a map `p : V -> C` such that the law of `(p(qv))_(q in F)` for uniform `v` is within `eps` in total variation of the law of `(P(qy))_(q in F)`.
- *Flexibly stable*: as in `dense-gap-subgroup-of-stable-group-gives-nonsofic`.

**Statement.** Let `H` be not closed and have a uniform gap. Let `Q` act on `X = {0,1}^(Q/H)` with the fair product measure by `(q.x)(c) = x(q^(-1)c)`, and let `W = (direct sum of Z/2 over Q/H) x| Q`.

1. `X` is not weakly contained in finite actions, and neither is any p.m.p. action of `Q` that has `X` as a factor.
2. If `Q` is flexibly stable, then `W` is not sofic.
3. If `W` is not sofic, then the action of `Q` on `X` is not sofic in the sense of Paunescu, https://arxiv.org/abs/1002.0605, Definition 1.4.
4. For every `d >= 3`, `SL(d,Z)` contains a free subgroup `H` of finite rank that is not closed and has a uniform gap. So item 1 holds for `Q = SL(3,Z)` and such an `H`, with no assumption on stability.

**What it means for SL(3,Z).** It is open whether `SL(3,Z)` has a nonsofic action (`sl3z-admits-nonsofic-action`). The finitely generated group `W` over `SL(3,Z)` in item 4 is a candidate: if it is not sofic, then `SL(3,Z)` has a nonsofic action, and it is not sofic if `SL(3,Z)` is flexibly stable, which is also open. If `W` is sofic, then `SL(3,Z)` is not flexibly stable.

**Hypotheses are needed.** If `H` is closed, `X` is weakly contained in finite actions, through the actions on `{0,1}^(Q/HK)`. The gap cannot be dropped in item 1: `Z` is not closed in `Q = Z[1/2]`, but `Q` is amenable and residually finite, so all its p.m.p. actions are weakly contained in finite actions. Stability cannot be dropped in item 2: for `Q` the semidirect product of `Z[1/2]^3` and `SL(3,Z)` and `H` that of `Z^3` and `SL(3,Z)`, item 1 holds, but `W` is an increasing union of residually finite groups, hence sofic (example found by a reviewer).

**Credit.** Gohla and Thom, https://arxiv.org/abs/2403.09582, Remark 3.16, record that `SL_n(Z)`, `n >= 3`, has actions that are not weakly contained in finite actions, citing Lubotzky and Shalom; item 4 gives generalized Bernoulli shifts of this kind. Alekseev and Thom, https://arxiv.org/abs/2512.15494, Theorem A(iv), treat the shift over `Q/N` for a normal Kazhdan subgroup `N`. The use of a subgroup with a uniform gap that finite quotients do not see is as in Bowen and Burton, https://arxiv.org/abs/1906.02172. Pinke, https://arxiv.org/abs/2610.35841 (26 October 2026, preprint), Proposition 3.3 and Corollary 3.4, has the argument of item 1 for infranormal Kazhdan subgroups: if `N` is the normal closure of such a subgroup `H`, then in every action that is weakly contained in finite actions each `H`-invariant set is `N`-invariant. It does not cover item 4, where `H` is free. This is not a priority claim.

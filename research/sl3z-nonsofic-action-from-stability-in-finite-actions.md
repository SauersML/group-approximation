---
rg: 2
id: sl3z-nonsofic-action-from-stability-in-finite-actions
kind: route
title: If SL_3(Z) is stable in finite actions, its shift over the cosets of a dense free subgroup with a uniform gap is not sofic
target: sl3z-admits-nonsofic-action
requires:
  - sl3z-is-stable-in-finite-actions
  - gap-subgroup-shift-not-wc-in-finite-actions
  - stable-finite-actions-sofic-actions-weakly-finite
---

Let `Q = SL_3(Z)`. By `gap-subgroup-shift-not-wc-in-finite-actions`, item 4, `Q` contains a free subgroup `H` of finite rank that is not closed and has a uniform gap. By item 1 of the same claim the shift of `Q` on `X = {0,1}^(Q/H)` is not weakly contained in finite actions.

**The two forms of weak containment.** That claim compares the joint laws of `(P(qy))_(q in F)`. The notion used in `stable-finite-actions-sofic-actions-weakly-finite` takes finitely many measurable sets `A_i`, a finite set of `q` and `eps`, and asks for a finite action with sets `B_i` such that the numbers `nu(A_i cap qA_j)` and those for the `B_i` differ by less than `eps`. The space `X` is not weakly contained in finite actions in this form either. Suppose it is. Apply it to the finite set `S` together with `m` and `1`, where `S` and `m` are as in the proof of item 1 of the gap claim, and to the single set `A = {x : x(H) = 1}`, get a finite `Q`-set `V` with a subset `B`, and let `p` be the indicator function of `B`. For `q` in this finite set, the probability that `p(qv) != p(v)` is `2|B|/|V| - 2|B cap q^(-1)B|/|V|`, which is within `4 eps` of the probability that `x` and `qx` have different values at `H`. The proof of that item 1 uses only these probabilities, for the finitely many `q` in `S` and `q = m`, so it gives the same contradiction.

`Q` is countably infinite and, by hypothesis, stable in finite actions. By `stable-finite-actions-sofic-actions-weakly-finite`, item 2, the action of `Q` on `X` is not sofic in the sense of Paunescu. So `Q` has a p.m.p. action that is not sofic. ∎

**Credit.** Gohla and Thom, https://arxiv.org/abs/2403.09582, Remark 3.16, already point out that stability in finite actions of a Kazhdan group would potentially give a nonsofic p.m.p. action, and that `SL_n(Z)`, `n >= 3`, has actions that are not weakly contained in finite actions. What this route adds is the particular action, a shift over the cosets of a free subgroup.

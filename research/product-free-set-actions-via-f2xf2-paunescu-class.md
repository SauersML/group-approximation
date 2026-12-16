---
rg: 2
id: product-free-set-actions-via-f2xf2-paunescu-class
kind: route
title: If every p.m.p. action of F2 x F2 is sofic, every action of a product of two free groups on a countable set is sofic, and so every countable group is left-right sofic
target: product-of-free-groups-set-actions-are-sofic
requires:
  - f2xf2-in-paunescu-class
  - sofic-bernoulli-shift-forces-sofic-set-action
  - sofic-action-class-closed-under-commensurability
---

Let `F` and `F'` be countable free groups. Both embed in `F_2`, so `F x F'` embeds in `F_2 x F_2`. The class of groups all of whose p.m.p. actions are sofic is closed under subgroups (`sofic-action-class-closed-under-commensurability`; also Alpeev, https://arxiv.org/abs/1706.01864, Theorem 5.2). So by `f2xf2-in-paunescu-class` every p.m.p. action of `F x F'` is sofic. By item 2 of `sofic-bernoulli-shift-forces-sofic-set-action` every action of `F x F'` on a countable set is sofic. This is the target.

**What it adds.** By `product-free-set-actions-reduce-to-left-right-actions` the target is equivalent to `every-countable-group-is-left-right-sofic`. In particular, if one countable group `Q` is not left-right sofic, then for some countable free groups `F`, `F'` mapping onto `Q` the generalized Bernoulli shift of `F x F'` over `Q` is not sofic, and `F_2 x F_2` has a nonsofic p.m.p. action, by co-induction. In this graph only the other direction between the two notions of soficity was available in general before `sofic-bernoulli-shift-forces-sofic-set-action`; see there for an earlier special case. ∎

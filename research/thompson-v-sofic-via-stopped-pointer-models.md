---
rg: 2
id: thompson-v-sofic-via-stopped-pointer-models
kind: route
title: V is the Röver–Nekrashevych group of the trivial self-similar group, so the subexponential activity theorem makes it sofic
target: thompson-v-is-sofic
requires:
  - subexponential-activity-rn-groups-are-sofic
---

The trivial group `G = 1` acting on the binary tree is self-similar, and its only element has activity
`theta(m) = 0`. Its Röver–Nekrashevych group consists of the homeomorphisms of `{0,1}^omega` that replace
prefixes and fix tails, which is `V`. So Corollary 1 of `subexponential-activity-rn-groups-are-sofic` applies.

For `G = 1` no element is ever active, the marks play no role, and the argument reduces to Sections 1 and 2
of that proof. The model there is the one of Chaudkhari, Juschenko and Muliarchyk, arXiv:2610.25415, so this
is a second write-up of their theorem and not an independent method.

---
rg: 2
id: fpbs-relative-subcriticality-from-operator-bound
kind: route
title: "A bounded connectivity operator is summable along amenable subgroups"
target: fpbs-amenable-wq-normal-relative-subcriticality
requires:
  - fpbs-operator-threshold-exceeds-pc
---

Let `p_c < p < p_(2->2)` and `K = ||T_p||_(2->2)`. Put
`t(h) = P_p(e <-> h)` for `h` in `H`. By invariance
`T_p(g, g') = t(g^(-1) g')` for `g, g'` in `H`.

Let `F_n` be right Følner sets of the amenable group `H`. Apply `T_p` to the
indicator function of `F_n`:

```text
sum_(h in H) t(h) |F_n ∩ F_n h^(-1)| / |F_n|  =  <T_p 1_(F_n), 1_(F_n)> / |F_n|  <=  K.
```

For every `h` the quotient on the left tends to 1. All terms are nonnegative,
so `sum_(h in H) t(h) <= K`. This is the target. That `H` is wq-normal is not
needed: the bound holds for every infinite amenable subgroup.

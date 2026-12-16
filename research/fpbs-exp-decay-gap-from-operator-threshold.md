---
rg: 2
id: fpbs-exp-decay-gap-from-operator-threshold
kind: route
title: "The operator threshold is at most the exponential decay threshold"
target: fpbs-pc-below-exp-decay-threshold-universal
requires:
  - fpbs-operator-threshold-exceeds-pc
  - fpbs-exp-decay-threshold-facts
---

Item 3 of `fpbs-exp-decay-threshold-facts` says `p_(2->2) <= p_exp`. With the first required claim, `p_c < p_(2->2) <= p_exp`. This is also (1.7) in OpenAI, [*Nonuniqueness of percolation on nonamenable quasi-transitive graphs*](https://github.com/openai/math/tree/main/preprints/Nonuniqueness-of-percolation-on-nonamenable-quasi-transitive-graphs-September-24-2026), 24 September 2026, Corollary 1.3.

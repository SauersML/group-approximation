---
rg: 2
id: fpbs-critical-volume-tail-from-critical-l2
kind: route
title: "The critical l2 bound contains the mean-field volume tail"
target: fpbs-critical-volume-tail-mean-field-universal
requires:
  - fpbs-nonamenability-bounds-critical-connectivity-operator
  - fpbs-critical-l2-iff-volume-tail-and-spectral-spreading
---

By `fpbs-critical-l2-iff-volume-tail-and-spectral-spreading` the critical l2 bound on a graph is equivalent to the two conditions (V) and (S) together. (V) is the target. The critical l2 bound is `fpbs-nonamenability-bounds-critical-connectivity-operator`.

OpenAI state the tail directly, with a lower bound of the same order: OpenAI, [*Nonuniqueness of percolation on nonamenable quasi-transitive graphs*](https://github.com/openai/math/tree/main/preprints/Nonuniqueness-of-percolation-on-nonamenable-quasi-transitive-graphs-September-24-2026), 24 September 2026, Corollary 1.3.

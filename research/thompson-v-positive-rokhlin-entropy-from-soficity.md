---
rg: 2
id: thompson-v-positive-rokhlin-entropy-from-soficity
kind: route
title: "A sofic group has no invisible element, so its Bernoulli shifts have full Rokhlin entropy"
target: thompson-v-has-positive-rokhlin-entropy-action
requires:
  - thompson-v-is-sofic
  - sofic-radical-localizes-bernoulli-deficit-witnesses
---

By `sofic-radical-localizes-bernoulli-deficit-witnesses`, if a Bernoulli shift over a countable group has Rokhlin entropy below its base entropy, then the group has a nontrivial
element that is trivial in every sofic approximation. `V` is sofic (`thompson-v-is-sofic`), so it has none. Hence the uniform Bernoulli shift over `V` on a finite
alphabet `A` has Rokhlin entropy `log |A|`, which is positive for `|A| >= 2`. It is free and ergodic because `V` is infinite.

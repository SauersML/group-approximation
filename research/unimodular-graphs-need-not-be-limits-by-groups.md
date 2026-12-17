---
rg: 2
id: unimodular-graphs-need-not-be-limits-by-groups
kind: route
title: "One fixed graph that is not a local weak limit, from a finitely generated nonsofic group"
target: unimodular-random-graphs-need-not-be-local-weak-limits
requires:
  - openai-leavitt-unit-nonsofic
  - rigid-graphs-are-limits-iff-their-group-is-sofic
---

This route does not use the papers of 2024.

By `openai-leavitt-unit-nonsofic` there is a nonsofic group, and its proof gives a finitely generated one, `G`. (In general: a group is sofic if all its finitely generated subgroups are.) By Corollary 3 of `rigid-graphs-are-limits-iff-their-group-is-sofic`, `G` has a finite generating set for which the Cayley graph, without labels and directions, is not a limit of finite graphs. `G` is infinite, since finite groups are sofic. A Cayley graph with the identity as its root is unimodular, because the group acts on it freely and transitively on the vertices. ∎

**Credit.** That a nonsofic group would give a negative answer to the question of Aldous and Lyons was known before such a group was found; Bowen, Chapman, Lubotzky and Vidick say so in https://arxiv.org/abs/2408.00110. For graphs without labels, the earliest source that we found is T. Gelander, https://arxiv.org/abs/2610.08581, Proposition 4.3 and Corollary 7.1. His graphs are coverings of finite graphs, ours are Cayley graphs.

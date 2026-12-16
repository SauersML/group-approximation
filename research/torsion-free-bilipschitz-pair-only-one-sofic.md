---
rg: 2
id: torsion-free-bilipschitz-pair-only-one-sofic
kind: claim
title: "Two torsion-free finitely presented groups can be bi-Lipschitz equivalent although one is residually finite and the other is not sofic"
distinct_from:
  soficity-not-visible-in-unlabelled-cayley-graphs: "There the two groups differ by a finite normal subgroup. Here both are torsion-free, so there are no finite kernels, and the reason is a bounded cocycle; the Cayley graphs are bi-Lipschitz equivalent, not isomorphic."
  torsion-free-hyperlinear-nonsofic-group: "That asks for a torsion-free nonsofic group that is hyperlinear; here hyperlinearity is not discussed."
---

**Statement** (given Thom, https://arxiv.org/abs/2612.24298, not refereed). Let `g >= 5`, let `Gamma` be a torsion-free subgroup of finite index in `Sp(2g,Z)`, and let `E` be the inverse image of `Gamma` in the universal cover of `Sp(2g,R)`. Then

1. `E` and `Gamma x Z` are finitely presented and torsion-free, and both have a finite classifying space;
2. there is a bijection `E -> Gamma x Z` that changes distances at most by a bounded factor, in both directions (word metrics for finite generating sets);
3. `Gamma x Z` is residually finite, and `E` is not sofic.

**What it adds.** The known pair with one Cayley graph differs by a finite normal subgroup, and one could hope that finite subgroups are the only reason why far-away eyes miss soficity. They are not.

**The bijection.** Every element of the universal cover has a *height*, a real number that measures how far it has turned (`f` below). An element of `E` is given by its shadow in `Gamma` and by the whole number below its height. One step changes the height by a bounded amount.

**Open.** Are there two torsion-free groups with *isomorphic* unlabelled Cayley graphs of which only one is sofic?

**Known before.** That bounded classes give quasi-isometric products is due to S. Gersten; that Deligne's extension and the product are quasi-isometric is a standard example. The nonsoficity is Thom's. We only put the two together; no priority is claimed.

**Status.** Written proof by an AI agent, checked by one AI reader; a few missing words named in the review were added afterwards. No human expert and no proof assistant has checked it.

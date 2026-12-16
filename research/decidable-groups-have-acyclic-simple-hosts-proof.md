---
rg: 2
id: decidable-groups-have-acyclic-simple-hosts-proof
kind: route
title: The host is a twisted Brin-Thompson group, and these have all the properties
target: decidable-groups-have-acyclic-simple-hosts
requires:
  - decidable-groups-embed-in-f-infinity-simple-groups
  - boone-higman-compiler-never-runs-the-decider
---

**The hosts.** In `decidable-groups-embed-in-f-infinity-simple-groups` the host is `H = SV_Λ`, for a faithful action of a
group `Λ` on a countably infinite set `S`. In `boone-higman-compiler-never-runs-the-decider`, by the addendum there, it is
`SV_Γ` for a faithful action of a group `Γ` on a countable set with at least two elements. Both contain `G`. The finiteness
properties and the generation by two elements in item 1 are part of the first claim.

**The properties.** Let `A` act faithfully on a nonempty countable set `S`.

- *Acyclic.* M. Palmer and X. Wu, *Embedding groups into acyclic groups*,
  [arXiv:2510.16879](https://arxiv.org/abs/2510.16879), Theorem 2.22: `SV_A` is acyclic.

- *Boundedly acyclic.* F. Wu, X. Wu, M. Zhao and Z. Zhou, *Embedding groups into boundedly acyclic groups*,
  [arXiv:2407.07703v4](https://arxiv.org/abs/2407.07703v4), Corollary 6.5: twisted Brin--Thompson groups are boundedly
  acyclic.

- *l2-invisible.* *Abstract twisted Brin--Thompson groups*, [arXiv:2603.24687v2](https://arxiv.org/abs/2603.24687v2),
  Corollary 7.15: `SV_A` is l2-invisible.

- *C\*-simple.* The same paper, Theorem 8.1: `SV_A` is C*-simple if the kernel of the action has trivial amenable radical.
  Here the kernel is trivial.

The statements were read in these papers, and their proofs were not checked here. ∎

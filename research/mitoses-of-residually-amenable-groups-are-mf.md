---
rg: 2
id: mitoses-of-residually-amenable-groups-are-mf
kind: claim
title: "The mitosis of a countable residually amenable group is MF, although in one finite-dimensional representation only virtually abelian groups survive it"
---

**ESTABLISHED**, given `amenable-edge-graphs-of-rf-groups-are-mf-with-traces`. Proof: `mitoses-of-residually-amenable-groups-are-mf-proof`.

**The construction** (Baumslag, Dyer and Heller). The *mitosis* of a group `G` is

    m(G) = < G, s, d | [g, s h s^-1] = 1,  d g d^-1 = g (s g s^-1)  for all g, h in G >.

So `s` carries `G` to a copy that commutes with `G`, and `d` turns each `g` into `g` times its copy. `G` embeds in `m(G)`.

**Theorem.**

1. If `G` is countable and residually amenable (for example amenable or residually finite), then `m(G)` is MF.
2. Let `pi` be a unitary representation of `m(G)` on a space of finite dimension. Then the closure of `pi(G)` is a compact group whose identity component is abelian. So `pi(G)` is virtually abelian.

**Why both parts together are of interest.** Part 2 comes from an energy: the square of the Hilbert-Schmidt norm on the Lie algebra adds over the two copies, so for the nonabelian part it would be twice itself. It is finite, so it is 0. One could hope that near-representations obey the same law. Part 1 says that they don't, in general. By
`fp-infinite-simple-amenable-group` there is a finitely presented infinite simple amenable group `S`. It has no nontrivial unitary representation of finite dimension: the image would be a finitely generated linear group, so residually finite, and `S` is infinite and simple. Still `m(S)` is MF, so `S` survives in near-representations of `m(S)`.

**Examples for part 2.** Every finite group `Q` survives, in dimension `|Q|^2`. The group `Z` survives with infinite image, in dimension 6. Both are in the proof.

**Not covered.** Finitely presented groups without finite quotients that are not residually amenable. For example: is the mitosis of Higman's group on five generators MF? That group itself is (`higman-groups-on-five-or-more-generators-are-mf`).

**A stronger statement for residually finite groups.** If `G` is residually finite, then `m(G)` is residually finite. This needs no theorem about MF; see the end of step 3 of the proof.

**Status.** Written by an AI agent on 17 December 2026. Another AI agent has read the theorem, both parts of the proof and both examples, and found them correct; the statement for residually finite groups is theirs. They also read the proof of the theorem on amenable edge groups in this graph, for the case that is needed here, but not the papers that it cites. No human expert has read any of it. We do not claim that it is new. A short web search (excerpts only) found nothing on mitoses and approximation by matrices.

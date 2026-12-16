---
rg: 2
id: few-broken-2-cells-make-a-group-cheap
kind: claim
title: "The broken 2-cells pay for the second L2-Betti number and for the gap between cost and first L2-Betti number: defect >= b_2^(2) + (cost - 1 - b_1^(2) + b_0^(2))"
distinct_from:
  broken-2-cells-at-least-second-l2-betti-number: that is the bound without the cost term; this is stronger, for each action separately, and has a different proof.
  kazhdan-groups-have-positive-tree-defect: infinite Kazhdan groups have cost 1 and b_1^(2) = 0, so for SL_3(Z) this bound is zero and that page is needed.
---

*Reroutings*, *broken* 2-cells and the *tree defect* `td(P)` are defined in `broken-2-cells-at-least-second-l2-betti-number`. The *cost* of a free action (Levitt, Gaboriau) is the infimum of the number of
edges per point over all ways to connect the points of each orbit.

**Theorem.** Let `P = <S | R>` be a finite presentation of a group `G`, and take any rerouting over a free action of `G` on `X`. Then

    sum over r in R of mu{ x : a(r, x) is not 1 }  >=  b_2^(2)(G) + ( cost(X) - 1 - b_1^(2)(G) + b_0^(2)(G) ).

The bracket is never negative (Gaboriau). So `td(P) >= b_2^(2)(G) + (cost(G) - 1 - b_1^(2)(G) + b_0^(2)(G))`.

**Idea.** Rerouted paths live in a tree, up to the broken 2-cells. So the rerouted edges can be replaced by the edges of a tree on which a groupoid acts, and there is no waste in a tree. This gives a new way to connect the orbits, with exactly one
relation for every broken 2-cell. Counting vertices, edges and relations gives the inequality.

**Consequences.**
1. If `td(P) = 0`, then `cost(G) = 1 + b_1^(2)(G) - b_0^(2)(G)`. So groups to which Son's method applies have the cost that Gaboriau's question predicts. For one relator this is the theorem of Poulin and Wrobel (arXiv:2606.23506v2),
   whose cutting method is also the source of Son's reroutings.
2. If the answer to `tree-defect-equals-second-l2-betti-in-dimension-two` is yes, then every infinite group with a finite aspherical 2-complex has cost `1 + b_1^(2)`. This is Gaboriau's question for these groups; we found no answer to it. So that question is at least as hard.
3. The action matters. Poulin and Wrobel report that OpenAI found a group with a reducible presentation that has free actions of different cost (preprint of 5 October 2026), and that their Corollary 4.3 on finite reducible presentations without proper powers therefore
   does not hold for all free actions. Over the actions with larger cost a fixed positive share of the 2-cells stays broken, although the
   defect of the presentation is zero.
4. If every free action has reroutings with defect close to `b_2^(2)(G)`, then `G` has fixed price. This is the case for right-angled Artin groups of graphs without triangles (known: Gaboriau).

**What is known and what is added.** Used: the inequality `cost - 1 >= b_1^(2) - b_0^(2)` (Gaboriau). That infinite groups with property (T) have cost 1 is due to Hutchcroft and Pete. Added here: the theorem. We found no earlier source (searches of 2026-12-16, not exhaustive).

**Status.** Proved in `few-broken-2-cells-make-a-group-cheap-proof`.

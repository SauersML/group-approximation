---
rg: 2
id: traffic-on-major-roads-can-be-infinite
kind: claim
root: true
title: "There is a scale-invariant road network with finite mean route length in which the traffic on the major roads is infinite as soon as short trips are weighted with an exponent above 3 (question 5 of David Aldous needs an extra assumption for 3 < β < 4)"
---

**Status (2026-12-17): open claim. A written proof exists; nobody but its author has read it.** It is a draft by an AI agent, [`research/artifacts/drafts-1217/traffic-on-major-roads-can-be-infinite-draft.md`](artifacts/drafts-1217/traffic-on-major-roads-can-be-infinite-draft.md). Until somebody else has read it, nothing on this page is proved. The search for earlier answers to exactly this point is not done yet.

**In plain words.** Let people drive from every place to every other place, and let the number of trips fall with the distance `r` like `r^(-β)`. There are then very many very short trips. In a good road network a short trip stays on small roads. But a few of them must take a long way round, for example around the end of a long road that they cannot cross. Do the major roads still carry a finite amount of traffic? It was known that the answer is yes if `β ≤ 3`. We claim that for `β > 3` it can be no, also if the mean length of a route is finite.

## Statement

Asked by David Aldous in *Scale-invariant random spatial networks*, Electron. J. Probab. 19 (2014), no. 15, https://arxiv.org/abs/1204.0817, Open Problem 5 (number 31 in the arXiv version): to show, "perhaps under regularity assumptions on the SIRSN", that for `2 < β < 4` the traffic is a locally finite measure on the major roads.

The traffic on a set `A` is `ψ(A) = ∫∫ |z-w|^(-β) len(R(z,w) ∩ A) dz dw`. The major roads `E_1` are the points of routes that have distance more than 1 from both ends.

**Claim.** *There is a SIRSN, in the full sense with `E D_1 < ∞` and `p(1) < ∞`, whose routes depend measurably on their end points, such that almost surely `ψ(E_1 ∩ B) = ∞` for some bounded set `B` and all `β > 3`.*

**Together with what was known.** Alec Kriebel proved in October 2026 (https://github.com/AlecKriebel/Math/pull/304) that `ψ(E_1 ∩ B)` is almost surely finite for `2 < β ≤ 3` in every SIRSN with measurable routes, and for `β < 4 - 2/(a+1)` if `E D_1^a < ∞`. If the draft is right, the bound `β ≤ 3` in the statement without a moment condition cannot be improved, and for each `β` in `(3,4)` some regularity assumption is needed.

## Idea of the construction

* *Roads.* The pair of disjoint trees of Le, Milenković, Solomon and Zhang (https://arxiv.org/abs/2508.11507). All points use the red tree. It cannot cross a blue road, so neighbours on the two sides of a blue road of length `G` would have to go around its end. This happens with probability about `1/G`, and the mean length would be infinite.
* *Crossings.* At a vertex on a blue road that is `2^i` times smaller than the road, one may cross with probability about `3/i`. A given place beside the road then has no crossing at any scale down to 1 with probability about `(log G)^(-3/2)`. The mean length is the sum of `(log G)^(-3/2)` over all `G = 2^h`, so of `h^(-3/2)`, and this is finite.
* *Traffic.* Beside one long blue road there are about `(2-δ)^i` pieces of relative size `2^(-i)` without a crossing. All short trips across such a piece go around the end of the road. Together they carry traffic of order `(2-δ)^i · 2^(-(4-β) i)`. For `β > 3` the sum over `i` is infinite.

## Attempts

* With a fixed probability `q` for a crossing at each scale the same argument works, but only for `β > 3 + c(q)` with a small `c(q) > 0`. The decreasing probabilities `3/i` give all `β > 3` at once.
* The example has `E D_1^a = ∞` for all `a > 1`, as it must have by Kriebel's theorem.

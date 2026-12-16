---
rg: 2
id: memorising-price-tends-to-infinity-for-some-group
kind: claim
title: "For some finitely generated group, the weight that a matrix network needs to get every product in the ball of radius n exactly right tends to infinity with n"
distinct_from:
  matrix-networks-have-an-error-floor: "That fixes the weight and asks how large the error must be. This fixes the error 0 and asks how large the weight must be."
artifacts:
  - notes/new-branches/tables-that-matrices-cannot-learn.md
---

**OPEN.** Sub-question of `matrix-networks-have-an-error-floor`. Posed on 2026-12-16; a short search on that day found no earlier version.

**In plain words.** A network that cannot represent a group can still store its multiplication table. Is there a group for which this becomes more and more expensive as the table grows?

**The memorising price.** Matrix networks are defined in `matrix-networks-have-an-error-floor`, and `tr` is the trace divided by `d`. Let `W` be a finite list of elements of a group that contains 1. The *memorising price* `w(W)` is the infimum, over all widths `d` and all matrix networks of width `d` with error 0 on `W`, of the largest of the numbers `tr(|M|^3)^(1/3)`, where `M` runs over all matrices of the network. (The note uses the cube of this number.)

**Exact statement.** There is a finitely generated group `G` with a finite generating set such that `w(B_n)` tends to infinity, where `B_n` is the ball of radius `n`.

**Known.** (Short arguments, not reviewed.)
- Always `1 <= w(W) <= |W|^(1/3)`. The lower bound is the inequality of Hoelder for the triple `(1, 1, 1)`. For the upper bound give each triple with product 1 its own block, all of the same relative size `t`, with entries `t^(-1/3)`. Each `x` lies in at most `|W|` such triples in each of the three positions.
- For a finite group the price is 1, by the regular representation.
- An error floor gives a price above 1: if every network with the cube bound has error at least `e` on `W`, with `e < 1`, then `w(W) >= (1 - e)^(-1/3)`. To see this, divide all matrices of an exact network by the largest weight. So in every countable group that is not hyperlinear some finite list has a price above 1 (`matrix-scores-fit-a-group-iff-hyperlinear`).

**A way in.** Tensor products give `w(W x W') <= w(W) w(W')`. Suppose that for one list `W` in one group the prices of `W`, `W x W`, `W x W x W`, ... are unbounded. Then the answer is yes: all finite powers of a countable group lie together in one finitely generated group, and each of these lists lies in some ball of it. So the question is whether repeating a table can multiply its price.

**Neighbours in the literature.** (Seen only in excerpts. As far as these show, neither treats tables of groups with the cube bound.)
- Briët and Palazuelos, https://arxiv.org/abs/1812.09726: Grothendieck's theorem fails for forms in three variables. So prices of tables in three variables need not stay below a constant.
- Palazuelos and Vidick, https://arxiv.org/abs/1512.00419: a survey on norms of games with three players and on what they say about repetition.

**What it would mean.** For such a group no fixed amount of weight is enough for all tables, whatever the width.

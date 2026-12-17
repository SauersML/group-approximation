---
rg: 2
id: every-infinite-torsion-group-has-two-crossing-orders
kind: claim
root: true
title: "Every infinite finitely generated group in which all elements have finite order has two orders in which any two places have a common step down"
distinct_from:
  memory-by-monotone-rules-needs-two-crossing-orders: that proves that monotone rules with two states need such orders; this asks whether they always exist.
---

**OPEN, in both directions.** *17 December 2026. The remarks below have proofs by hand that nobody but their author, an AI agent, has read. They are in `research/artifacts/drafts-1217/every-infinite-torsion-group-has-two-crossing-orders-draft.md`.*

Two orders on a group `G` *cross* if there is a finite set `B` such that for all `g`, `h` in `G` some `s` in `B` gives `gs <_1 g` and `hs <_2 h`.

*Why it matters.* Without such orders no monotone rule with two states remembers one bit in noise. Every group with an element of infinite order has them, and so has every group that is not amenable. So a group without them would be an amenable torsion group, found without looking for one.

## What is known to us (unread)

- **A sufficient condition without orders.** Suppose there are finite sets `X`, `Y` in `G` such that no finite nonempty `Ω` satisfies `ΩX ⊂ ΩY^(-1)`, and none satisfies `ΩY ⊂ ΩX^(-1)`. Then the rule `new(g) = max_x min_y old(gxy)` has no still islands, so `G` has crossing orders. Both `X` and `Y` need at least two elements in a torsion group.
- **Finite subgroups are no obstacle by themselves.** If `G` is not locally finite, then for every `c > 0` there is a probability with finite support that gives every finite subgroup less than `c`.
- **The set is closed.** The groups with `k` marked generators that have orders crossing by steps from the ball of radius `r` form a closed set. So if a family of infinite groups can be approximated, on every ball and for every `r`, by its own members without such orders, then some infinite group has no crossing orders at all.

## Attempts

*For "yes":*
- *Functions on several scales.* A bounded function has a lowest place, and there the problem starts again on the next smaller scale. This would live with one unbounded function on the largest scale.
- *Distance from a far point.* It fails at the middle of long shortest paths if the steps are symmetric. It would live with a lopsided distance whose balls have no opposite points.
- *Cutting few edges on average.* At the border of a region all edges of one place are cut at once, but every place may lose only a few.

*For "no":*
- *Finite subgroups that cover all steps.* If `a` lies only in the first and `b` only in the second, `ab` lies in neither. So for steps from a ball of radius 2 or more this never works.
- *Crystal groups with a point reflection.* They stop only rules that treat both colours alike.
- *Pieces that look like a finite group, with few exits.* The exits must be scattered so that every place sees only few of them. Whether this is possible is open. It is the heart of the matter.

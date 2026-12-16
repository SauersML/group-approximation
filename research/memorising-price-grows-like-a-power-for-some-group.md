---
rg: 2
id: memorising-price-grows-like-a-power-for-some-group
kind: claim
title: "For some infinite finitely generated group, the weight that a matrix network needs to get every product in a large ball exactly right is at least a fixed positive power of the number of elements of the ball"
distinct_from:
  memorising-price-tends-to-infinity-for-some-group: "That asks only that the price is unbounded. This asks for growth like a power."
artifacts:
  - notes/new-branches/tables-that-matrices-cannot-learn.md
---

**OPEN.** Sub-question of `matrix-networks-have-an-error-floor`. Posed on 2026-12-16; a web search on that day found no earlier definition of this price.

**In plain words.** Is there a group for which a network can do nothing essentially better than to store the multiplication table entry by entry?

**Exact statement.** There are an infinite group `G` with a finite generating set and a number `c > 0` such that `w(B_n) >= |B_n|^c` for all large `n`. Here `B_n` is the ball of radius `n`, and `w` is the memorising price defined in `memorising-price-tends-to-infinity-for-some-group`.

**Known.** Plain storing gives `w(B_n) <= |B_n|^(1/3)`, so `c` can be at most 1/3.

**What it would mean.** For such a group the best network and plain memory differ at most in the exponent.

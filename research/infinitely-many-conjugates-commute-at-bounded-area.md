---
rg: 2
id: infinitely-many-conjugates-commute-at-bounded-area
kind: claim
title: "Some finitely presented group has an involution with infinitely many conjugates that commute with it at bounded area"
refuted_by:
  - finite-mark-centralizer-commutator-area-is-proper
---

**REFUTED** by `finite-mark-centralizer-commutator-area-is-proper`: for `p` of finite order, the area of `[p, y]` tends to infinity as `y` runs through different elements that commute with `p`, for every choice of words.

**Statement.** There are a finitely presented group, a word `p` that represents an element of order 2, a number `A` and infinitely many different conjugates `g p g^-1`, each with a word for `g` such that `[p, g p g^-1]` is a product of at most `A` conjugates of relators.

**Why it was wanted.** Counting relators would then make infinitely many projections in every model commute at one price. See `non-mf-via-conjugates-commuting-at-one-price`.

---
rg: 2
id: tree-coupled-yes-no-games-do-not-need-infinity
kind: claim
title: Yes/no games whose couplings come from a tree, in particular those that treat all pairs of questions alike, never need infinite entanglement
distinct_from:
  yes-no-games-tame-graphs-are-minor-closed: that allows all coupling strengths on certain graphs; this allows complete graphs of any size, but only certain strengths.
---

Yes/no games, `v_fin` and `v_inf` are defined in `yes-no-games-tame-graphs-are-minor-closed`.

## Statement

Let `T` be a finite rooted tree in which every inner vertex has at least two children, with the questions `1, ..., n` as leaves. Let `a_1, ..., a_n` be nonzero real numbers and let every inner vertex `z` of `T` carry a real number `σ(z)`. For two questions `i ≠ j` let `i∧j` be their lowest common ancestor, and suppose

    r_ij = a_i a_j σ(i∧j)     for all i ≠ j.

Then `v_fin = v_inf`, for all biases `b_1, ..., b_n`.

This stays true if any number of further questions `q` is added, each with a bias `b_q`, a vertex `z(q)` of `T` and a real number `ρ_q`, with couplings `r_iq = ρ_q a_i` to the leaves `i` below `z(q)` (a leaf counts as below itself) and no other couplings.

## Special cases

1. **All pairs alike.** If all `r_ij` are equal, then `v_fin = v_inf`, for every number of questions and all biases. (Take one inner vertex.) Such games were used to show that sets of quantum correlations need not be closed (Dykema, Paulsen and Prakash, five questions). So their best value may be out of reach of every single finite strategy, but finite strategies come as close as one likes.
2. **Four questions.** If all six couplings are nonzero and two of the three products `r_12 r_34`, `r_13 r_24`, `r_14 r_23` are equal, then `v_fin = v_inf`. If one coupling is 0, the same holds by `yes-no-games-tame-graphs-are-minor-closed`. So a four-question game that is still open must have six nonzero couplings, three different products and at least one nonzero bias.

**Known before.** For three questions this is the method of J. Wang, arXiv:2611.02604, Section 3, which also rests on the theorem of Bercovici, Collins, Dykema, Li and Timotin. The new part is that the theorem can be applied along a tree.

**Status of novelty.** Searches on 2026-12-16 (web and arXiv) found no earlier version. MathSciNet and zbMATH were not checked.

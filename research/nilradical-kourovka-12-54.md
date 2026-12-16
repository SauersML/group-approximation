---
rg: 2
id: nilradical-kourovka-12-54
kind: claim
title: Some normal-valued lattice-ordered group has a lattice of convex l-subgroups that no abelian lattice-ordered group has (Kourovka 12.54, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 14 December 2026:
[record](https://nilradical.ai/results/kourovka-12-54/),
[Lean theorem `K1254.kourovka_12_54`](https://github.com/alunik/kourovka-lean/blob/a46e19a0c3c2b6f007b5635072a08af9f70796c5/Kourovka/Problem1254/K1254/Theorem.lean#L9),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/65eafd745000fab01a7d73759f66fc9b88544efb/docs/walkthroughs/12.54.md).
Their record credits S. H. McCleary for the question and earlier examples, W. Iberkleid, J. Martínez and W. Wm. McGovern for Conrad frames, W. C. Holland and S. H. McCleary for ordered wreath products, S. Wolfenstein and J. A. Read for normal-valued groups, and M. Ploščica and F. Wehrung for realization results in small cardinalities.

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement with its definitions and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

For a lattice-ordered group (ℓ-group) `G` let `C(G)` be the lattice of its convex ℓ-subgroups. There is a normal-valued ℓ-group `G` such that `C(G)` is not isomorphic to `C(A)` for any abelian ℓ-group `A`. *Normal-valued* means: a convex ℓ-subgroup `M` that is maximal among those without a given element is normal in the smallest convex ℓ-subgroup that properly contains it.

**The example is uncountable.** It is built from a very large family of variables, and the proof uses this.

## The question

Kourovka Notebook 12.54, S. H. McCleary, 1992: is there such a `G`? Without the condition "normal-valued" McCleary knew examples. **Answer: yes.** The question is answered as printed. For countable `G` there is no such example: there `C(G)` always comes from an abelian ℓ-group (F. Wehrung). For normal-valued `G` the same holds as long as there are at most `ℵ_1` principal convex ℓ-subgroups (Iberkleid, Martínez and McGovern; Ploščica and Wehrung). We quote both from their record. It adds that the new example also answers Question 4.3.3 of Iberkleid, Martínez and McGovern in the negative.

## The idea

- In an abelian ℓ-group quotients are torsion-free. So from `pa ≡ c` and `pb ≡ c` follows `a ≡ b`. The lattice `C(G)` can see such congruences.
- `G` consists of all functions that ℓ-group terms define on the maps `(t, u) ↦ (t + r, u + f(t))` of the plane, ordered first by the first coordinate.
- If `C(G)` came from an abelian group, one could choose three elements for three variables such that each pair is compared by terms that do not contain the third variable. This is where the large family is needed (Cantor's diagonal argument).
- Now change one input a little. The comparison of the first two is destroyed, the two others stay. This contradicts the rule for `pa`, `pb`, `c`.

## What it means for us

- **More than asked:** nothing beyond the question and the remark on Question 4.3.3.
- **Our pages:** none is touched.
- **Next question:** none that we would take up. The size of the example is essential, see the earlier results above.

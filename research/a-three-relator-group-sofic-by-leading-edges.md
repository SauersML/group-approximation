---
rg: 2
id: a-three-relator-group-sofic-by-leading-edges
kind: claim
title: "Leading edges at work: an explicit group with three relators, two of them proper powers, that has defect zero, although elements of order 2 and of order 3 lie in all its subgroups of finite index"
distinct_from:
  leading-edges-save-2-cells: that is the general theorem; this is an example with two relators that are proper powers, which is outside the theorems of Son on one-relator groups and reducible presentations.
  one-relator-groups-sofic: that is about one relator; this group is not a one-relator group.
---

**The group.** Let `g = t b t c t` and

    G = < a, b, c, t | [a, b]^2 = 1,  [a, c]^3 = 1,  (g a g^(-1)) a (g a g^(-1))^(-1) = a^2 >.

**Theorem.**
1. In `G` the element `a` has infinite order, `[a, b]` has order 2, and `[a, c]` has order 3. There is no element of order 6.
2. `a` is trivial in every finite quotient of `G`. So every subgroup of finite index in `G` contains `[a, b]` and `[a, c]`. In particular `G` is not residually finite and not virtually torsion-free.
3. `G` has tree defect zero. So `G` is sofic, all its actions are sofic, and every group with amenable or free kernel and quotient `G` is sofic.
4. `G` is not isomorphic to a one-relator group, or to a group with a reducible presentation where at most the last relator is a proper power. So Son's theorems (arXiv:2610.02213v3, Theorems 1.1 to 1.3) do not apply to `G`.

**How it works.** The first two relators have leading edges with the generators `b` and `c`, the third one has a leading edge with the generator `t`. So all three kinds of 2-cells can be saved at once, although two of them are proper powers. The third relator is that of Baumslag and Gersten for `a` and `g`; it kills `a` in all finite quotients, and with `a` all the torsion.

**A second proof that `G` is sofic.** Let `Q` be the group with the relators `[a, b]`, `[a, c]` instead of their powers. It has defect zero, also by leading edges, and the kernel of `G -> Q` is a free product of groups of order 2, groups of order 3 and a free group. So `G` is sofic by `residually-solvable-kernels-over-defect-zero`.

**What is known and what is added.** *Soficity alone was within reach of known theorems.* The reviewer of this page found two reasons. First, put `x = b t`, `y = c t` and `a' = t^(-1) a t`; then `g = t x y`, and `G` is an HNN extension with stable letter `t` over infinite cyclic groups. Second, the kernel of the map to `Z` with `t -> 1` and `a, b, c -> 0` is an increasing union of groups that are built from `< a, b | [a, b]^2 >`, `< a, c | [a, c]^3 >` and the solvable group `< a, y | y a y^(-1) = a^2 >` by amalgams over infinite cyclic groups. So it is sofic, and so is `G`. The second reason works for all words `g` with the following property: the exponent sum `k` of `t` is positive, and every letter `b` or `c` in `g` has a *height*, the exponent sum of `t` to its left, strictly between 0 and `k`. This contains all words in which `t` has positive exponents only. By the same argument all measure-preserving actions of `G` are sofic. The details are in the review. They were found by the reviewer and checked by the author; nobody else has read them.

Added here: `G` has defect zero, so also all its actions on countable sets are sofic. For words `g` with a letter `b` or `c` of height at most 0 or at least `k` the second reason does not apply as it stands. We have not looked for other reasons there, and we do not claim that there is none.

**The same holds** for all exponents `m, n >= 2` in place of 2 and 3 in statements 1 (with the orders `m` and `n`, and no element of an order that divides neither `m` nor `n`), 2 and 3, and for all reduced words `g` in `b, c, t` that begin and end with a letter `t` or its inverse and have exponent sum of `t` different from 0.

**Status.** Proved in `a-three-relator-group-sofic-by-leading-edges-proof`.

## Attempts

- **Two relators, `< a, b, t | [a, b]^2, (g a g^(-1)) a (g a g^(-1))^(-1) = a^2 >` with `g = t b t^2`.** The three properties hold, but the group is not new. Put `h = g`; then `b = t^(-1) h t^(-2)`, so `b` can be eliminated, and we get the group of Baumslag and Gersten in `a, h`, a new generator `t`, and one last relator `[a, t^(-1) h t^(-2)]^2`. This is Son's Theorem 1.3. With `g = t b t` the group even splits as an amalgam over a cyclic group.
  So one kind of torsion is not enough to leave Son's theorem by a simple argument; two kinds are.
- **The search for a group that is newly sofic by leading edges (2026-12-16).** Aim: one explicit group with two or three relators whose soficity cannot be seen in another way. *Not found.* The words `g = t b t c t` and `g = t b t^2 c t^3` were tried, and for both the reviewer found the reasons above. The two-relator group with `g = t b t^2` is covered by the second reason too. So a new example needs a word with a letter `b` or `c` of height at most 0 or at least `k`, and one must also exclude the other maps to `Z`. Nobody has looked for one. What is new in the method are statements about whole classes: all one-relator quotients with amenable or free kernel, and all actions.

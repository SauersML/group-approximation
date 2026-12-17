---
rg: 2
id: mixing-actions-of-subgroups-of-q-mix-of-all-orders
kind: claim
title: "Mixing implies mixing of all orders for a torsion-free abelian group exactly when it embeds in the rational numbers"
distinct_from:
  mixing-implies-mixing-of-all-orders: "that is OpenAI's theorem for the group of integers. Here the group is any countable torsion-free abelian group, for example the rational numbers."
  which-abelian-groups-have-mixing-of-all-orders: "that is the general theorem for countable abelian groups, of which this is the case without torsion."
---

**Theorem.** For a countable torsion-free abelian group `G ≠ 0` these are equivalent.

1. Every mixing measure-preserving action of `G` on a probability space is mixing of all orders.
2. `G` does not contain `Z²`. In other words, `G` is isomorphic to a subgroup of `Q`.

The definitions are on `which-abelian-groups-have-mixing-of-all-orders`.

**Why the case of `Z` is not enough.** In the discrete group `Q` "far away" means that every finite set is left. The times `1/2, 1/3, 1/4, ...` do this, although they stay in an interval. For tuples of such times OpenAI's theorem for one transformation says nothing.

**The reason in this case.** Suppose the time 1 acts on the functions of modulus 1 that keep a correlation with the system like the multiplication by a number `α`. Then the time `1/M` acts like an `M`-th root of `α`. If `α` is no root of unity, such a root has a degree of at least a constant times `M`, by Northcott's theorem on heights. So these functions, seen at the times `0, 1/M, 2/M, ...`, are as independent as they can be, up to a constant factor, and this contradicts zero entropy.

**What was known before.** From 1 to 2: Ledrappier's example for `Z²` (1978), and for `Q^d`, `d ≥ 2`, a remark in R. Miles and T. Ward, *Mixing actions of the rationals* (arXiv:math/0501142, 2005), page 6. From 2 to 1: OpenAI for `Z` (2026), and for *algebraic* actions of `Q` given by a prime ideal the paper of Miles and Ward, Proposition 2.3.

**Status.** A special case of `which-abelian-groups-have-mixing-of-all-orders`; what that proof uses from elsewhere and who has read it is said there. For this case an AI agent wrote a separate and simpler proof, and another one read it and found it correct. No human expert has read either.

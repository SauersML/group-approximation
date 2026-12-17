---
rg: 2
id: locally-compact-abelian-groups-mixing-of-all-orders
kind: claim
title: "For which locally compact abelian groups mixing implies mixing of all orders: all without compact open subgroups, and otherwise it depends on the discrete quotient"
distinct_from:
  which-abelian-groups-have-mixing-of-all-orders: "that is the case of discrete groups, on which this page builds."
  mixing-actions-of-rn-are-mixing-of-all-orders: "that is the case of groups without compact open subgroups, on which this page builds."
---

This puts together the theorems of two other pages. **Both rest on OpenAI's proof (2026) for one transformation.** Case 1 below is the theorem of `mixing-actions-of-rn-are-mixing-of-all-orders`, which is proved there for all these groups and not only for `R^n`. Case 2 is reduced here to discrete groups, that is to `which-abelian-groups-have-mixing-of-all-orders`.

**Theorem.** Let `G` be a second countable locally compact abelian group that is not compact. Consider the actions of `G` on probability spaces that preserve the measure and are continuous, which means that `g ↦ μ(A ∩ gA)` is continuous for all measurable `A`. Every mixing action of this kind is mixing of all orders if and only if one of the following holds.

1. `G` has no compact open subgroup. Equivalently, `G` contains a closed subgroup isomorphic to `R`.
2. For one compact open subgroup `H` of `G`, or equivalently for every one, the discrete group `G/H` contains none of `Z²`, `Z(p^∞)²` with a prime `p`, and the direct sums of infinitely many nontrivial finite groups.

"Mixing" means that `μ(A ∩ gB) → μ(A)μ(B)` when `g` leaves every compact set. "Mixing of all orders" means that `μ(d_1A_1 ∩ ... ∩ d_kA_k) → μ(A_1) ... μ(A_k)` for all `k` when all `d_i - d_j`, `i ≠ j`, leave every compact set.

**Examples.**

| It is true for | It is false for |
|---|---|
| `R^n`, and `R × Z^n` | `Z²`, and `T × Z²` for the circle `T` |
| the `p`-adic numbers `Q_p` | `Q_p²` |
| `Q_p × Q_l` for different primes | the field `F_q((t))` of formal Laurent series |
| the adeles of `Q` | the finite adeles of `Q` |

The last line shows what one real direction of time does: the adeles are the product of `R` and the finite adeles.

**A paper.** [For which groups does mixing imply mixing of all orders?](../papers/mixing-and-groups/mixing-and-groups.pdf), with the proof told once from beginning to end.

**What was searched.** Nothing beyond the searches named on the two other pages.

**Status.** Derived by hand by an AI agent from the two other pages. Two other AI agents have read it and found it correct; the two sentences they missed are added. No human expert has read it, and it is not formalized. What the two other pages take from elsewhere is said there.

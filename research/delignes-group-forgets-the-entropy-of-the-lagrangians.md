---
rg: 2
id: delignes-group-forgets-the-entropy-of-the-lagrangians
kind: claim
title: "Prediction: in genus g at least 5 the least forgetting per move of Deligne's group is g + 1 times the sum of the positive Lyapunov exponents, which is the entropy of the space of Lagrangian subspaces"
distinct_from:
  forgetting-is-the-exponent-of-a-random-traveller: "That says what the forgetting rate F counts, for every group. There its value is known for no group that is not sofic. This predicts the value for one."
  thom-deligne-extensions-nonsofic-in-genus-at-least-5: "That says that these groups are not sofic, so F > 0. This predicts the number."
---
**OPEN. A prediction, written on 16 December 2026 before any proof was written.** What was there at this moment: the reasons below, thought through but not checked.

**The group.** `E_g` is the inverse image of `Sp(2g,Z)` in the universal cover of `Sp(2g,R)`: Deligne's extension of `Sp(2g,Z)` by an infinite cyclic centre. For `g >= 5` it is not sofic (`thom-deligne-extensions-nonsofic-in-genus-at-least-5`, a preprint).

**The number.** `mu` is a probability on `E_g`, and `F(E_g,mu)` is the least entropy that finite machines must lose per move if they follow `E_g` better and better while random elements come in with the law `mu` (`finite-machines-follow-every-group-but-must-forget`). It is also the exponent with which finite worlds can fool a traveller who walks at random. Let `l_1 >= l_2 >= ... >= l_g >= 0` be the Lyapunov exponents of the random products in `Sp(2g,R)`: the `i`-th axis of an ellipsoid grows like `e^(l_i n)`.

**Prediction 1.** Suppose that `mu` is a *Furstenberg measure*: it has a finite first moment, its support generates `E_g`, and the boundary of the walk is the space of full isotropic flags with a measure in the natural class. (The number `F` is then defined as for finite sets of letters.) Suppose also that among the numbers

    h_k = (2g + 1 - k) (l_1 + ... + l_k),      k = 1, ..., g,

the last one, `h_g`, is the smallest. This holds for example if `l_1` is much larger than the sum of the others. Then for `g >= 5`

    F(E_g, mu)  =  (g + 1) (l_1 + l_2 + ... + l_g).

**Prediction 2.** For every Furstenberg measure `F(E_g, mu)` is the smallest of those `h_k` for which `E_(g-k)` is sofic. So for one `mu` only finitely many values are possible. (`E_0` and `E_1` are sofic; for `E_2`, `E_3`, `E_4` this is not settled on our pages.)

**In words.** `h_k` is the entropy of the walk as it is seen on the space of isotropic subspaces of dimension `k`; for `k = g` these are the Lagrangian subspaces. The full entropy of the walk is `2g l_1 + (2g-2) l_2 + ... + 2 l_g`. If `l_1` is much larger than the others, the prediction is about `(g+1)/(2g)` of it: a machine for Deligne's group must forget a little more than half of what the walk forgets, and need not forget more.

**Why we expect it.**

- *Not more.* The stabilizer in `E_g` of a rational Lagrangian subspace is residually finite: over the matrices that preserve such a subspace the extension splits, up to a sign. So one can put finite floors over the rational Lagrangians, walk there, and start again when the height becomes too large. There are about `T^(g+1)` rational Lagrangians of height at most `T`, and the height grows like `e^((l_1 + ... + l_g) n)`. So this machine forgets `(g+1)(l_1 + ... + l_g)` per move.
- *Not less.* `F` is the entropy of some stationary action (`forgetting-is-the-exponent-of-a-random-traveller`, Theorem 3). It does not preserve the measure, because `E_g` is not sofic. By a rigidity theorem of Boutonnet and Houdayer ([arXiv:1908.07812](https://arxiv.org/abs/1908.07812), Theorem B; after Nevo and Zimmer) such an action has a flag space as a factor. So its entropy is at least the smallest of the `h_k`.

**How it could fail.** The machine may need more than the count of heights says. Or the rigidity theorem does not apply to the actions that machines have as limits. Or a subgroup that we do not see gives a cheaper machine; for Prediction 1 the lower bound says that there is none.

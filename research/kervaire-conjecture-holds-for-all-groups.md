---
rg: 2
id: kervaire-conjecture-holds-for-all-groups
kind: claim
title: The Kervaire conjecture is true - adding one generator and one relation to a nontrivial group never gives the trivial group
distinct_from:
  kervaire-laudenbach-nonsingular-conjecture: that says that the old group embeds, for every relation whose exponent sum in the new generator is not zero; this says only that the new group is not trivial, for every relation.
---

**ESTABLISHED by citation (2026-12-16)**, route `kervaire-conjecture-holds-for-all-groups-citation`. Not our result: it is
due to OpenAI, September 2026. A second proof goes through a later theorem of OpenAI, route
`kervaire-conjecture-via-nonsingular-equations`.

Let `A` be a group other than the trivial one, let `t` generate an infinite cyclic group, and let `w` be any element of
the free product `A * <t>`. Then the quotient of `A * <t>` by the normal closure of `w` is not trivial.

If the exponents of `t` in `w` add up to 1 or -1, more is true: `A` embeds in the quotient.

**Kourovka 17.94** (J. Mycielski) asks whether the free product of the infinite cyclic group and a nontrivial group can be the normal closure of a single element. By this theorem it cannot. The [Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), version of 14 December 2026, marks the problem as solved by a preprint of OpenAI, an AI solution confirmed by N. V. Bogachev.

**What it gives us.** No group `A` and no `w` as in `deficiency-zero-kervaire-failure-yields-whitehead-counterexample` can
exist, so that way to a counterexample is closed. The audit `kawauchi-weak-kervaire-rests-on-unresolved-inputs` is about
an older claimed proof; its verdict on that proof stands.

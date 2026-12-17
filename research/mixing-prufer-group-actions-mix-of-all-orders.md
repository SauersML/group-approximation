---
rg: 2
id: mixing-prufer-group-actions-mix-of-all-orders
kind: claim
title: "Every mixing action of a Prüfer group is mixing of all orders"
distinct_from:
  mixing-implies-mixing-of-all-orders: "that is OpenAI's theorem for one transformation, that is for the group of integers. In a Prüfer group every element has finite order, so the theorem for the integers says nothing about it."
  which-abelian-groups-have-mixing-of-all-orders: "that is the general theorem for countable abelian groups, of which this is the simplest case without elements of infinite order."
---

**Theorem.** Let `p` be a prime and `C = Z(p^∞)` the group of all complex numbers `z` with `z^(p^n) = 1` for some `n`, as a discrete group. Every mixing measure-preserving action of `C` on a probability space is mixing of all orders. The definitions are on `which-abelian-groups-have-mixing-of-all-orders`.

A Prüfer group is a time without direction: it has no past and no future, it is a union of longer and longer cycles, each inside the next. For the *square* of a Prüfer group the statement is false: `mixing-not-of-order-three-for-square-of-prufer-group`.

**The reason in this case.** A cyclic module of a Prüfer group over `Q`, or over a field with a prime number of elements, either has dimension at most 1, with trivial action, or the translates of its generator under the subgroup of order `p^n` span at least a fixed share of the `p^n` dimensions that are possible. So a function of modulus 1 that keeps a correlation with the system either stands still, against mixing, or is new at a positive share of all times, against zero entropy. (Over the complex numbers there are other modules, but only these fields occur.)

**The question.** A. Danilenko, Séminaires & Congrès 20 (2010), page 255, asks whether mixing rank one actions of locally normal groups, which include the abelian torsion groups, are mixing of all orders. For the Prüfer groups the answer is yes, also without rank one.

**Status.** A special case of `which-abelian-groups-have-mixing-of-all-orders`; what that proof uses from elsewhere and who has read it is said there. For this case an AI agent wrote a separate and simpler proof, and another one read it and found it correct. No human expert has read either.

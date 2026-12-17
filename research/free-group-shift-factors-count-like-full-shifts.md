---
rg: 2
id: free-group-shift-factors-count-like-full-shifts
kind: claim
title: Over a free group every direct factor of a full shift has the sofic entropy of one full shift, for every sofic approximation
distinct_from:
  direct-factors-of-full-shifts-over-free-groups: that counts the colourings over every finite picture, and is the source of the number b; this draws the consequence for sofic entropy.
  bernoulli-entropy-or-paradox: that asks when direct factors of Bernoulli shifts have an additive size; this shows that over free groups the sofic entropies agree on the factors with finite memory.
---
**ESTABLISHED** by [[free-group-shift-factors-count-like-full-shifts-proof]].

Let `G` be a free group of finite rank and `A^G = X x X'` by a homeomorphism that commutes with `G`, `A` finite. Let `b` be the number of `G`-fixed points of `X`.

**Theorem.** The sofic entropy of `X`, topological or for the measure that `X` inherits from the uniform measure on `A^G`, is `log b` with respect to every sofic approximation of `G`.

It follows from the theorem of `direct-factors-of-full-shifts-over-free-groups`: `X` has exactly `b^|V|` points over every finite `G`-set `V`.

**Why it is not obvious.** For groups that are not amenable the sofic entropy of an action can depend on the finite pictures one counts with. This does not happen for pieces that split off from a full shift over a free group. So sofic entropies do not tell such a piece from a system of independent dice. Whether it is one, we do not know,
not even after multiplying by more dice.

**History of this page.** At first it also stated the count itself. That was already on the earlier page `direct-factors-of-full-shifts-over-free-groups`; the proof given here is now a second route to that page.

**Status.** Written and checked by AI only. No human has checked it.

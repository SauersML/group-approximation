---
rg: 2
id: free-group-shift-factors-count-like-full-shifts
kind: claim
title: Over a free group every direct factor of a full shift has exactly b^|V| points over every finite picture V, so all sofic entropies give it the size of one full shift
distinct_from:
  full-p-shift-over-rfrs-groups-is-direct-prime: that counts along one tower of normal subgroups, for many groups; this counts over all finite G-sets, for free groups, and needs a different idea, the switching of two edges.
  bernoulli-entropy-or-paradox: that asks when direct factors of Bernoulli shifts have an additive size; this shows that over free groups the sizes coming from finite pictures agree, for factors with finite memory.
---
**ESTABLISHED** by [[free-group-shift-factors-count-like-full-shifts-proof]].

Let `G` be a free group of finite rank and `A^G = X x X'` by a homeomorphism that commutes with `G`, `A` finite. For a finite `G`-set `V` let `X(V)` be the set of equivariant maps `V -> X`. This is the set of colourings of the finite graph `V` that obey the local rules of `X`. For `V = G/L` it is the set of points of
`X` fixed by `L`.

**Theorem.** Let `b` be the number of `G`-fixed points of `X`. Then `|X(V)| = b^|V|` for every finite `G`-set `V`.

**Corollaries.**
- `X` has the same number of points fixed by `L` as the full shift with `b` symbols, for every subgroup `L` of finite index. This extends Theorem 3.10 of T. Meyerovitch, https://arxiv.org/abs/1407.8343, from `Z^d` to free groups, and answers part of the problem printed there.
- The sofic entropy of `X`, topological or for the measure that `X` inherits from the uniform measure on `A^G`, is `log b` with respect to every sofic approximation of `G`.

**Why it is not obvious.** For groups that are not amenable the sofic entropy of an action can depend on the finite pictures one counts with. The theorem says that this does not happen for pieces that split off from a full shift over a free group. In the language of `bernoulli-entropy-or-paradox`: the
sofic entropies do not tell such a piece from a system of independent dice. Whether it is one, we do not know, not even after multiplying by more dice.

**Status.** Written and checked by AI only. No human has checked it. We found no earlier source for free groups of rank at least two.

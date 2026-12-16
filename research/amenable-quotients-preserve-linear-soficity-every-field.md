---
rg: 2
id: amenable-quotients-preserve-linear-soficity-every-field
kind: claim
title: Over every field, an extension of a linear sofic group by an amenable group is linear sofic
distinct_from:
  amenable-quotient-preserves-metric-approximability: that is the published theorem for four approximation classes, whose linear part rests on a constant proved over the complex numbers only; this is the linear part alone, proved directly over every field.
---

Let `K` be a field and let `1 -> N -> G -> A -> 1` be an exact sequence of groups with `A` amenable. If `N` is K-linear sofic, in the sense of `linear-sofic-separation-one-half-over-every-field`, then so is `G`.

**Credit.** Not new as a statement: for countable groups over `C` it is Arzhantseva--Paunescu, arXiv:1212.6780, Theorem 9.3. Stolz, arXiv:1309.7830, Theorem 5.3, states it over every field; for the proof he refers to theirs. The proof here follows the same plan, induction over a Folner set, and uses the uniform constant of `linear-sofic-separation-one-half-over-every-field`.

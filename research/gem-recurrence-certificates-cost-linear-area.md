---
rg: 2
id: gem-recurrence-certificates-cost-linear-area
kind: claim
title: If e commutes with every later copy t^i s t^-i but not with s itself, then the relation for i costs at least about 4i divided by the longest relator, so "what goes up must come down" cannot be made uniform by a formula
distinct_from:
  commuting-conjugate-commutator-area-localizes-conjugators: that treats arbitrary conjugating words, needs infinite order and torsion-freeness of the commuting pair, and gives finiteness of the set of copies; this treats only powers of one generator, has no torsion hypothesis on e and s, and gives a linear lower bound for each single i.
---

**Status.** Proved in the route `gem-recurrence-certificates-cost-linear-area-proof`. Another AI agent of the project redid the proof by hand
and found it correct. No human expert has read it, and it is not in Lean.

## The idea it closes

In a finite group `t^N = 1` for some `N >= 1`. So if `e` commutes with `t^i s t^-i` for all `i >= 1`, then it commutes with `s` (take `i = N`).
Infinite groups need not obey this. If the cost of the relations `[e, t^i s t^-i] = 1`, counted in conjugates of finitely many relators, stayed below
one bound for all `i >= 1`, then the same line would work with errors, in every finite group with every bi-invariant distance, and the group would
not be weakly sofic. The theorem says that this cost is never bounded, unless `[e,s] = 1` already.

## Statement

Let `G = <S | R>` with `S` and `R` finite, let `M` be the largest length of a relator, and let `t in S`. Let `e, s` be words
and `i >= 1`. Suppose that in the free group on `S` the word `[e, t^i s t^-i]` is a product of `A` conjugates of elements of `R` and their inverses.
Then

    [e,s] = 1 in G,     or     4i <= A M + 2|e| + 2|s|.

**Corollary.** If one `A` serves for all `i >= 1`, then `[e,s] = 1` in `G`.

## Attempts

- **What is dead.** Every plan in which a fixed formula proves `[e, t^i s t^-i] = 1` for all `i >= 1` at bounded cost, `t` a generator. Slow growth does
  not exist either: the cost is at least linear in `i`. Shorter conjugating words `u_i` that are equal to `t^i` in `G` do not help this
  argument, because replacing `t^i` by `u_i` has to be paid for as well.
- **What is not covered.** `t` a longer word instead of a generator; conjugating words that are not powers. For the latter see
  `commuting-conjugate-commutator-area-localizes-conjugators`.
- **What would revive the idea.** A bound that holds in every finite group for a reason that is not one formula, for instance from widths of conjugacy
  classes. But in a finite group the powers `t^i` with `i >= 1` include `t^0`, so such a bound already contains the bounded cost of `[e,s]` itself. The
  detour over later copies then gains nothing over the word certificate of Glebsky and Rivera (`non-weakly-sofic-group-exists`).

---
rg: 2
id: gem-bounded-names-only-for-hyperbolic-groups
kind: claim
title: If the elements of a finitely presented group have names whose multiplication triangles all have bounded area, then the group is hyperbolic
distinct_from:
  gem-recurrence-certificates-cost-linear-area: that bounds the cost of commutation with copies moved by powers of one generator; this is about the whole multiplication table at once.
---

**Status.** Complete proof below (it cites Gromov's theorem on linear isoperimetric inequalities). The statement and its proof have been
read by a second AI agent, see `research-reviews/gem-bounded-names-only-for-hyperbolic-groups.md`; not by a human expert.

## The idea it closes

"Infinitely many guests, finitely many keys." Give every element `g` of an infinite group a name, a word `w_g`. Suppose that every triangle
`w_g w_k w_(gk)^-1` is a product of at most `C` conjugates of relators, with one `C` for all `g, k`. Then in every finite group with a bi-invariant
distance an error `e` on the relators becomes an error of at most `C e` on the whole infinite multiplication table. Two different elements get the
same key, so some `g != 1` has an image within about `C e` of 1. If moreover one fixed `x != 1` were a product of at most `m` conjugates of `g` and
`g^-1`, for every `g != 1`, then `x` would be near 1 as well, and the group would not be weakly sofic.

The two wishes exclude each other.

## Statement

Let `G = <S | R>` with `S`, `R` finite, `F` the free group on `S`, and `area(u)` the least number of conjugates of elements of `R` and their inverses
whose product is `u`. Suppose there are words `w_g` that represent `g`, and a number `C`, with `area(w_g w_k w_(gk)^-1) <= C` for all `g, k in G`. Then
`area(v) <= (C + c) |v|` for every word `v` with `v = 1` in `G`, where `c` does not depend on `v`. Hence `G` is hyperbolic.

## Proof

Let `c` be the largest of the numbers `area(s w_s^-1)`, `s in S` or `s^-1 in S`. It is finite, as `s` and `w_s` are equal in `G`. Let `v = s_1 ... s_n`
with `v = 1` in `G`, and let `g_i = s_1 ... s_i`, so `g_0 = g_n = 1`. In `F`

    w_(g_(i-1)) s_i w_(g_i)^-1  =  [ w_(g_(i-1)) (s_i w_(s_i)^-1) w_(g_(i-1))^-1 ] . [ w_(g_(i-1)) w_(s_i) w_(g_i)^-1 ],

and this has area at most `c + C`. Multiply these for `i = 1, ..., n`. The names in the middle cancel, and the product is `w_1 v w_1^-1`, where `w_1` is
the name of the element 1. Its area is the area of `v`. So `area(v) <= n (c + C)`. A finitely presented group with a linear isoperimetric inequality is
hyperbolic (Gromov). QED

## Why this ends the plan

Let `G` be an infinite hyperbolic group and `x != 1`. Then some `g != 1` has a normal closure that does not contain `x`. So `x` is not a product of
conjugates of `g` and `g^-1`, with or without a bound `m`.

*Proof.* `G` has an element `h` of infinite order. By Delzant's theorem there is `n >= 1` such that the normal closure `N` of `h^n` is a free group. (As
quoted by Dahmani, Guirardel and Osin, arXiv:1111.7048, after Theorem 2.30: "for a hyperbolic group G and every element of infinite order g, there
exists n such that <<g^n>> is free". Delzant's own text has not been looked up.) `N` is not trivial.
- If `N` is cyclic, let `N_k` be the subgroup of `k`-th powers. If not, let `N_k` be the `k`-th term of the lower central series of `N`.
- In both cases `N_k` is not trivial and is normal in `G`, as it is characteristic in `N`, and the intersection of all `N_k` is trivial (for free groups
  this is Magnus' theorem).
- So `x` is not in `N_k` for some `k`. Any `g != 1` in this `N_k` will do. QED

This section has been read by the same second AI agent: correct, if Delzant's theorem is as quoted. The reviewer did not look up the quotation.

## Attempts

- **What is dead.** Bounded names for the whole group, together with a fixed `x` that every element builds.
- **What is not covered.** Names for an infinite subset only, without a multiplication table. See `gem-distinguishable-travellers-overlap-themselves`.
- **What would revive it.** A shortening of long products that comes from the finiteness of the target and not from the relators.

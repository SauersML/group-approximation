---
rg: 2
id: infinitely-many-primes-for-each-primitive-root
kind: claim
title: Every integer that is neither -1 nor a square is a primitive root modulo infinitely many primes (OpenAI)
distinct_from:
  extended-riemann-hypothesis-holds: that is a statement on zeros, from which the density of these primes follows by Hooley; this is an earlier lower bound with another proof.
---

**ESTABLISHED (literature import)** by `infinitely-many-primes-for-each-primitive-root-citation`. The result is OpenAI's, not ours.

Let `a` be an integer, not `-1` and not a square. There are `c > 0` and `x_0` such that for every `x >= x_0` at least `c x/(log x)^2` primes `p` with `x < p < 2x` have `a` as a primitive root: `a`
generates the multiplicative group of the field with `p` elements.

**What it gives us.**

Two direct consequences for groups we use all the time.

- *Baumslag--Solitar groups.* `BS(1,a) = <x, t | t x t^-1 = x^a>` maps onto the full affine group `AGL_1(p)` of order `p(p-1)`, by `x -> (y -> y+1)`, `t -> (y -> ay)`, exactly when `a` is a primitive root modulo `p`.
  So for these `a` it has infinitely many sharply 2-transitive finite quotients of this kind.
- *Lamplighter groups.* For different primes `l` and `p` the polynomial `1 + X + ... + X^(p-1)` is irreducible over the field with `l` elements exactly when `l` is a primitive root modulo `p`. So for every prime `l` there are
  infinitely many `p` for which the lamps of `Z/l wr Z/p` are the direct sum of the constant part and one irreducible module of dimension `p - 1`.

**What it does not say.** It gives no density. The formula of Artin and Hooley for the density follows with `extended-riemann-hypothesis-holds`.

Source: OpenAI, *Primitive roots for every admissible integer base*, 4 October 2026, https://github.com/openai/math/tree/main/preprints/Primitive-roots-for-every-admissible-integer-base-October-4-2026

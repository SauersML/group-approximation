---
rg: 2
id: gem-relator-made-of-relators-has-an-orbit-gap
kind: claim
title: An element that is often a product of m commutators of its own conjugates moves nothing or a fixed share of every finite orbit
distinct_from:
  gem-shrinking-relator-descent-is-impossible: "That closes a road in which the relators get shorter under an endomorphism. This is a positive lemma: they get shorter by commutators, once orbits with many mistakes are cut out."
---
**Picture.** Look at the set of places where a rule is broken. If the group moves this set around, two copies of it hardly meet, and a commutator of two copies of the mistake is a much smaller mistake. If the set fills a fixed share of an orbit, cut the whole orbit out.

**Lemma.** Let `H` be a group and `r` an element. Let `a_i, b_i, c_i` (`i = 1..m`) be elements of `H` and `p > 0` such that in every finite quotient `P` of `H` at least `p|P|` elements `g` satisfy

`r = product over i of [r^(a_i g b_i), r^(c_i)]` in `P`, where `x^y = y^(-1) x y`.

Then in every transitive action of `H` on a finite set `O`, `r` moves no point or at least `(p/3m)|O|` points.

**Corollary.** Suppose in addition that `H` is stable in permutations: almost-actions of `H` on finite sets are close to actions on the same sets. Let `N` be the normal closure of `r` and suppose that `H/N` has no finite quotient except 1. Then no nontrivial element of `H/N` survives in an imitation by shuffles. In particular `H/N`, if it is not trivial, is not sofic.

## Proof

**Commutators of shuffles.** If `a, b` are permutations with supports `A, B`, then `[a,b]` moves at most `3|A n B|` points. Indeed the number of these points is the number of `x` with `xab != xba` (actions on the right). If `x` is in neither support, both sides are `x`. If `x` is in `A` but not in `B`, then `xba = xa`, and `xab != xa` forces `xa` into `B`; also `xa` is in `A`, so there are at most `|A n B|` such `x`. The same holds with `a` and `b` exchanged, and at most `|A n B|` points are in both.

**Lemma.** Let `S` be the support of `r` in `O`, `|S| = s|O|`, and `P` the finite image of `H`. The support of `r^y` is the image of `S` under `y^(-1)` or `y`, depending on the side of the action. Since `P` is transitive, for fixed subsets `A, B` the average of `|gA n B|` over `g` in `P` is `|A||B|/|O|`. So the average over `g` of `sum_i 3 |supp r^(a_i g b_i) n supp r^(c_i)|` is `3m s^2 |O|`. For the good `g` this sum is at least `|S| = s|O|`. Hence `p s <= 3m s^2`, so `s = 0` or `s >= p/(3m)`.

**Corollary.** By stability an imitation of `H/N` may be replaced by actions of `H` on finite sets `V` in which `r` moves at most `e|V|` points, `e -> 0`. Let `T` be the union of the orbits on which `r` moves something. By the lemma `|T| <= (3m/p) e |V|`. On every other orbit `r` acts trivially, so `H/N` acts, and it acts trivially because its image is a finite quotient. So every element of `H` moves at most `|T|` points, and this share tends to 0. QED

## What is missing

We know no group `H` to which the corollary applies.

- If the identity holds in `H` itself for one `g`, then `N/[N,N] = 0`. For free `H` this forces `N = 1`. For finitely generated virtually free `H` it makes the rational cohomological dimension of `H/N` at most 1, so that `H/N` is virtually free (Dunwoody) and residually finite. So `H` must be built from infinite pieces.
- The lemma asks for the identity only in the finite quotients of `H`, which is weaker. Whether this helps for virtually free `H` is open here.

## Status

Written on 17 December 2026. The step with orbits is due to a second agent, who proposed it as the repair of a first version; the text above has not been read by a third one.

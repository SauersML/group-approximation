---
rg: 2
id: gem-slope-for-a-switch-over-any-hotel-proof
kind: route
title: Put lamps on a finite set whose bad places are hard to cover, and let the switch be the number of steps to the nearest centre
target: gem-slope-for-a-switch-over-any-hotel
requires: [gem-weakly-sofic-groups-closed-under-extensions]
---

The notation is that of `gem-slope-for-a-switch-over-any-hotel`. By `gem-weakly-sofic-groups-closed-under-extensions` every weakly sofic group has covering models, there called cover-sofic. From here on only covering models are used.

## Proof

**Centres.** We may take `nu < 1`. Let `A` and `B` be the words in `B(4r)` in and not in `ker(pi)`, let `k >= #B(2r)/nu + #B(4r) + 1`, and take `Y` as above. Call a place `y` *good* if every `w in B(4r)` fixes `y` exactly if `pi(w) = 1`. The places that are not good are covered by the sets `Mov(a)`, `Fix(b)`.
Let `S` be a maximal set of good places `s` such that the balls `B(r)s` are disjoint. If `y` is good, its ball meets some `B(r)s`, so `y in B(2r)s`. Hence

    S is not covered by fewer than 1/nu sets t Mov(a), a in A, t in T.        (*)

Otherwise their shifts by `B(2r)` would cover all good places, and `Y` would be covered by at most `k` sets.

**The group.** Let `P` be the semidirect product of all functions `a : Y -> Z/4n` with `T`, where `(ta)(y) = a(t^-1 y)`. Let `dist` be the distance to `0` in `Z/4n`. Let `|(a,t)|` be the smaller one of `1` and the infimum of all numbers `m nu + sigma` for which there is a union `Z` of `m` sets
`t' Mov(a')`, `a' in A`, `t' in T`, with `Mov(t)` in `Z` and `dist(a(y)) <= sigma n` for all `y` outside `Z`. This is a length:

- *Products.* If `Z`, `Z'` serve for `(a,t)`, `(a',t')`, then `Z u Z'` serves for the product, because outside of it `t^-1 y = y` and the values add up. Inverses are clear.
- *Conjugation.* A shuffle in `T` carries `Z` to a union of the same kind. A function `g` changes `a(y)` by `g(y) - g(t^-1 y)`, and this is `0` outside `Z`.

**The slope.** For `y in Y` let `C(y)` be the number of steps from `y` to the nearest point of `S`, where a step applies some `l_i` or its inverse; if it is larger than `n`, or if there is no such path, let `C(y) = n`. Let `c = (C, 1)`, and let `w in F` act by `(0, w)`.

- *Steps of L.* `[c, l_i]` is the function `C(y) - C(l_i^-1 y)`. It is `-1`, `0` or `1` at every place. So `|[c, l_i]| <= 1/n`, with `Z` empty.
- *The witness.* Let `s in S`. Then `C(s) = 0`. If `C(h^-1 s) < n`, there is a word `v` in the `l_i` of length less than `n` with `v h^-1 s in S`. This point lies in the ball of `s`, as `n <= r`, so it is `s`. As `s` is good, `v h^-1 = 1` in `H`, so `h in L`, a contradiction.
  So `[c, h]`, which is the function `C(y) - C(h^-1 y)`, has the value `-n` at every point of `S`. If `|[c, h]| < 1`, some `Z` with `m < 1/nu` contains `S`, against (*).
- *Relations.* If `w in A`, then `Z = Mov(w)` shows `|w| <= nu`.
- *Other words.* If `w in B` and `|w| < 1`, then `Mov(w)` lies in some `Z` with `m < 1/nu`, so `Y = Z u Fix(w)` is covered by at most `k` sets, a contradiction. QED

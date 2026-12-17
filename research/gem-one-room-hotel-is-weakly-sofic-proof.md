---
rg: 2
id: gem-one-room-hotel-is-weakly-sofic-proof
kind: route
title: The kernel of forgetting the switch is free, and a slowly growing height on a finite quotient gives models by hand
target: gem-one-room-hotel-is-weakly-sofic
requires: [closure-weakly-sofic-class-permanence]
---

The notation is that of `gem-one-room-hotel-is-weakly-sofic`.

## Proof of the first sentence

Send `c` to `1`. This maps `G` onto `H`. `G` is an HNN extension of `H`, and the kernel meets every conjugate of `H` trivially, so it acts freely on the Bass--Serre
tree and is free. A free group is sofic and `H` is residually finite, so `closure-weakly-sofic-class-permanence` applies.

## The models for z, by hand: a gentle slope

Put `w_i = u l_i u^(-1)`, so `w_1, ..., w_m` generate `L'`. Fix `n`. Since `l` is not in `L'`, no word of length less than `n` in the `w_i` and their inverses is
equal to `l^(-1)` in `H`. These are finitely many words and `H` is residually finite, so this stays true in some finite quotient `Q` of `H`.

Let `A = Z/4n`, and let `F` be the semidirect product of `A^Q` and `Q`, where `(q.a)(x) = a(q^(-1) x)`.

- *Distance.* For `a in A^Q` let `|a| = min(1, max_x dist(a(x), 0)/n)`. All elements of `F` outside `A^Q` have length `1`. Since `A` is abelian and `Q` permutes the
  coordinates, conjugate elements have the same length. The triangle inequality holds on `A^Q`, and it is clear as soon as one factor has length `1`.
- *The slope.* For `x in Q` let `C(x)` be the length of `x` as a word in the `w_i` and their inverses, but at most `n`, and `n` if `x` is no such word. Let `C in A^Q` be
  this function and put `c = u^(-1) C u`.
- *The relations.* Those of `H` hold exactly. `[C, w_i]` is the function `C(x) - C(w_i^(-1) x)`, which is `-1`, `0` or `1` everywhere. So `|[C, w_i]| <= 1/n`. Since
  `[c, l_i] = u^(-1) [C, w_i] u`, also `|[c, l_i]| <= 1/n`.
- *The witness.* `u c u^(-1) = C`, and `[C, l]` has at `x = 1` the value `C(1) - C(l^(-1)) = 0 - n`. So `|z| = 1`.

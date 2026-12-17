---
rg: 2
id: gem-two-rival-majorities-proof
kind: route
title: Ask the characters of R^2 which coordinate is louder; two row operations give opposite majorities of three quarters, so almost no character is left
target: gem-two-rival-majorities
requires: []
---
Notation as in the statement.

## Proof of the lemma

**The voters.** `R^2` is a countable commutative group in which every element has square `1`. Its characters are the pairs `(f,g)` of linear maps `R -> F_2`, with the value `(-1)^(f(r)+g(s))` at `(r,s)`. So there is a probability measure `m` on these pairs with

    <(r,s)x, x> = integral of (-1)^(f(r)+g(s)) dm,        |(r,s)x - x|^2 = 4 m( f(r)+g(s) = 1 ).

Let `M = m( (f,g) is not (0,0) )`. By the second formula `|ax - x|^2 <= 4M` for every `a`, so it is enough to bound `M`.

**Row operations hardly change the vote.** As `E_u` has square `1`, the measure of the vector `E_u x` is the image of `m` under `(f,g) -> (f, g + f(u . ))`, where `f(u . )` is the map `r -> f(ur)`. If `y` is another vector of length `1`, the measures of `x` and `y` differ on every
set by at most `2|x - y|`: they are the squared lengths of the projections of `x` and `y`. So for `u` in `R_2` the image of `m` differs from `m` by at most `2e` on every set. The same holds for `F_u` and `(f,g) -> (f + g(u . ), g)`.

**Loudness.** Let `v(f)` be the first `l` such that `f` is not `0` on `R_l`, and `v(0) = infinity`. Call `g` *louder* than `f` if `v(g) < v(f)`.

*Claim.* Let `(f,g)` be not `(0,0)`, with `v(f) > 2`. If `u` is drawn from `R_2` at random, then `g + f(u . )` is louder than `f` with probability at least `3/4`.

If `f = 0`, then `g` is not `0` and the claim is clear. Otherwise let `l = v(f)`, so `3 <= l < infinity`. As `f` is `0` on `R_(l-1)` and not on `R_l`, there is a word `w` of length `l` with `f(w) = 1`. Write `w = pq = p'q'`, where `p` has length `1` and `p'` has length `2`.
- `f(p . )` is `0` on `R_(l-2)`, and not on `R_(l-1)`, as `f(pq) = 1`.
- `f(p' . )` is not `0` on `R_(l-2)`, as `f(p'q') = 1`.

So these two maps are linearly independent on `R_(l-1)`. Hence the linear map that sends `u` in `R_2` to the restriction of `f(u . )` to `R_(l-1)` has rank at least `2`, and takes each value with probability at most `1/4`. In particular `f(u . ) = g` on `R_(l-1)` has probability at most `1/4`. In all other cases
`g + f(u . )` is not `0` on `R_(l-1)`, so it is louder than `f`. This proves the claim.

**Two rival majorities.** Let `d` be the measure of the pairs for which `f` or `g` is not `0` on `R_2`. By the second formula for `(b,0)` and `(0,b)`, `d <= 2D e^2/4 = D e^2/2`. Average the images of `m` over all `u` in `R_2`. By the claim

    m( g is louder than f )  >=  (3/4)(M - d) - 2e,

and by the same argument with `F_u`

    m( f is louder than g )  >=  (3/4)(M - d) - 2e.

The two events exclude each other, and both exclude `(0,0)`. So `(3/2)(M - d) - 4e <= M`, that is `M <= 3d + 8e <= 8e + (3/2) D e^2`. QED

In words: after a random row operation of the first kind three quarters of the voters say that `g` is louder, after one of the second kind three quarters say that `f` is louder. But these operations hardly change anybody's mind. So there are hardly any voters.

## Proof of the corollary

`R^2` is normal in `G`. So the space of all vectors that `R^2` fixes is carried to itself by `G`, and so is its orthogonal complement. Let `x = x_0 + x_1` be the corresponding sum. If `y` is a vector of length `1` in the complement, then `M = 1` for `y`: the space of the character `(0,0)` is the space of fixed vectors.
Put `k = 1/(8 + 2D)`. If all `g` in `T` moved `y` by at most `k`, the lemma's bound would give `1 <= 8k + (3/2) D k^2 < 1`. So some `g` in `T` moves `x_1` by at least `k |x_1|`. As `|gx - x| >= |gx_1 - x_1|`, we get `|x_1| <= e/k`, and `|ax - x| = |ax_1 - x_1| <= 2e/k`. QED

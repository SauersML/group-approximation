---
rg: 2
id: gem-movement-at-most-m-times-mistakes-proof
kind: route
title: Play k boards at once, so that a small share becomes a large one while the ratio of mistakes to movement stays small
target: gem-movement-at-most-m-times-mistakes
requires: []
---
The complete proof, with all constants, is the section "Proof" of `gem-movement-at-most-m-times-mistakes`. Its steps:

1. **The easy direction.** If the length of `w` is at most `m` times the largest length of finitely many relators, then `w` dies in every imitation, because the relators do.
2. **If the inequality fails,** there are for each `n` a finite thing and a tuple `s` in it with `D = l(w(s)) > 0`, while the first `n` relators have length at most `D/n`. Here `D` may be tiny.
3. **Blow up.** Replace `s` by its action on `k` boards at once. For shuffles this is `X^k`; for the operator norm and for ranks the `k`-th tensor power, with `k` about `1/D`; for the average size the `k`-th tensor power of `(s + 1) tensor conj(s + 1)`, with `k` about `1/D^2`. Mistakes grow at most `k`-fold (their squares, for the average size), so they stay of order `1/n`. The movement of `w` becomes at least a constant: `1 - 1/e`, `0.95`, `1/8`, `0.66` in this order.
4. **All finite groups.** No powers are needed. The price of an element is the number of conjugates of relators and their inverses that it takes to write it, divided by `n` and cut off at 1.
5. **Conclusion.** The new tuples form an imitation of the group in which `w` survives.

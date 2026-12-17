---
rg: 2
id: gem-almost-commuting-is-not-near-commuting
kind: claim
title: Over every field, a matrix can commute with a representation of the integers up to rank two and still be far in rank from everything that commutes with it exactly
distinct_from:
  commuting-repair-forces-half-dimension-rank: that repairs the clock and shift over the complex numbers, where the commutator is small in the average norm but has full rank; here the commutator itself has rank two, the field is arbitrary, and one matrix is kept.
  centralizer-rounding-cannot-bound-rank-distance-by-profile: that concerns permutations and a rectangle profile for one kept word; this is a rank statement with a fixed bound two on the commutator, applied to the seed of the test group.
---

**Not reviewed.** The proof is below. It answers a question about ranks: if `rank(kx - xk) <= e n` for finitely many moves `k`, is `x` within `c(e) n`, in rank, of
a matrix that commutes with all of them, with `c(e) -> 0` for `e -> 0`? If the `k` are kept as they are, the answer is no for the integers.

## Statement

Let `K` be a field, `n >= 3` odd, `h = (n+1)/2`, and let `s` be the cyclic shift `e_p -> e_(p+1)` on `K^n`, with `p` modulo `n`. Let `x` be diagonal with one value
at the places `0, ..., (n-3)/2` and another value at the other places. Then

1. `rank(s x - x s) = 2`, so `rank(s^m x - x s^m) <= 2|m|` for all integers `m`;
2. `rank(s^h x - x s^h) = n - 1`;
3. every matrix `y` with `sy = ys` has `rank(x - y) >= (n-1)/2`.

*Proof.* `s^(-m) x s^m - x` is diagonal, and its entry at `p` is the value of `x` at `p + m` minus that at `p`. For `m = 1` it is not zero exactly at the two ends of
the interval; `s^m x - x s^m` is a sum of `|m|` terms of rank 2. For `m = h`, a step of `h` carries each of the `(n-1)/2` places of the interval out of it, and
each other place into it, except `p = n - 1`, which goes to `(n-1)/2`. If `y` commutes with `s`, it commutes with `s^h`. So
`s^h x - x s^h = s^h (x - y) - (x - y) s^h` has rank at most `2 rank(x - y)`.

## Consequences

- **Groups.** Let `V` be a finitely generated group with a homomorphism onto the integers. Let `V` act on `K^n` through `s`. Then each `k in V` commutes with `x` up to rank
  `2|m(k)|`, where `m(k)` is its image, and 3. holds for all `y` that commute with `V`. The same is true for a homomorphism onto the infinite dihedral group: let the
  reflection act by `p -> (n-3)/2 - p`, which commutes with `x`.
- **Padding does not help.** Add any representation of `V` as a second block, and let `x` be `1` there. The first block of a matrix that commutes with `V` commutes with `s`.
  So the rank distance is still at least `(n-1)/2`, also if the second block makes the model faithful.
- **The seed of the test group** `G_0 = < u, x, g | g u^2 g^(-1) = u, [x, u^2] = 1 >` (`gem-centralizer-seed-forces-metric-growth`). Let `u = s^h`, so `u^2 = s`, and let `g` be the
  permutation `p -> hp` of the places. Then `g u^2 g^(-1) = u` exactly, `[x, u^2] = 1` up to rank 2, and `x` and `u` are as far from commuting as `n - 1`. Here everything that
  commutes with `u^2` commutes with `u`, exactly as in the argument without errors; `x` is just not near any of it.

## Attempts

- **"Almost commutes with V" implies "near the commutant of V", for ranks, as a road to a group without rank models.**
  - *The step that breaks.* Already `V = <u^2>`, infinite cyclic, violates it, by 3. A proof must use more about `V` than that it is finitely generated.
  - *Changing `V` as well does not save the seed.* If the shift is cut at the two ends of the interval and each piece is closed to a cycle, the new shift `s'` differs from `s` by
    rank at most 2 and commutes with `x`. But `s'` keeps the interval, so `s'^h` differs from `u = s^h` at `n - 1` places at least. The link between `V` and `U` is lost.
  - *What would revive it.* The sentence for one particular `V` whose models have no such intervals, for example the group of programs of the hotel, or a weaker sentence in which `x`
    is changed only after averaging over many rooms. We did not check whether the group of programs has an infinite dihedral quotient; if it has, the sentence is false there too.

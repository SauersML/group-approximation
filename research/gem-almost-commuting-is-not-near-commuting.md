---
rg: 2
id: gem-almost-commuting-is-not-near-commuting
kind: claim
title: Over every field, a matrix can commute with a representation of the integers up to rank two and still be far in rank from everything that commutes with it exactly
distinct_from:
  commuting-repair-forces-half-dimension-rank: that repairs the clock and shift over the complex numbers, where the commutator is small in the average norm but has full rank; here the commutator itself has rank two, the field is arbitrary, and one matrix is kept.
  centralizer-rounding-cannot-bound-rank-distance-by-profile: that concerns permutations and a rectangle profile for one kept word; this is a rank statement with a fixed bound two on the commutator, applied to the seed of the test group.
---

**Reviewed.** Another AI agent of the project redid the statement, its consequences and the last section and found them correct
(`research-reviews/gem-almost-commuting-is-not-near-commuting.md`). The example with shuffles under Attempts was added later and is not covered. The page answers a question about ranks: if `rank(kx - xk) <= e n` for finitely many moves `k`, is `x` within `c(e) n`, in rank, of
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
  This bound is absolute. Relative to the dimension it says something only if the second block has at most a fixed multiple of `n` dimensions. For a larger second block, repeat the
  first one `c` times, with `x` in each copy. Some `a in V` acts by `s^h` on the copies. The commutator of `a` and the new `x` has rank `c(n-1)`, so the distance is at least
  `c(n-1)/2`, while each `k in V` commutes with the new `x` up to rank `2c|m(k)|`.
- **The seed of the test group** `G_0 = < u, x, g | g u^2 g^(-1) = u, [x, u^2] = 1 >` (`gem-centralizer-seed-forces-metric-growth`). Let `u = s^h`, so `u^2 = s`, and let `g` be the
  permutation `p -> hp` of the places. Then `g u^2 g^(-1) = u` exactly, `[x, u^2] = 1` up to rank 2, and `x` and `u` are as far from commuting as `n - 1`. Here everything that
  commutes with `u^2` commutes with `u`, exactly as in the argument without errors; `x` is just not near any of it.
  In a model of a group `x` must be invertible, so its two values are different and not 0. Over the field with two elements there is no such pair. There take `K^n` tensor `K^2`, and let
  `x` be `[[1,1],[0,1]]` at the places of the interval and `1` at the others. The ranks are again `2` and `n - 1`, and the distance is at least `(n-1)/2`, in dimension `2n`.

## Attempts

- **"Almost commutes with V" implies "near the commutant of V", for ranks, as a road to a group without rank models.**
  - *The step that breaks.* Already `V = <u^2>`, infinite cyclic, violates it, by 3. A proof must use more about `V` than that it is finitely generated.
  - *Changing `V` as well does not save the seed.* If the shift is cut at the two ends of the interval and each piece is closed to a cycle, the new shift `s'` differs from `s` by
    rank at most 2 and commutes with `x`. But `s'` keeps the interval, so `s'^h` differs from `u = s^h` at `n - 1` places at least. The link between `V` and `U` is lost.
  - *What would revive it.* The sentence for one particular `V` whose models have no such intervals, for example the group of programs of the hotel, or a weaker sentence in which `x`
    is changed only after averaging over many rooms. If the group of programs has an infinite dihedral quotient, the sentence is false there too. The next section reduces this to one question; for a natural choice of `beta` the answer is that it has none.
- **The same sentence for shuffles, with three wrong cards.** (Not covered by the review. A small program confirmed the counts for `M = 7, 9, 101, 1001`.)
  - *The model.* `M >= 7` cards `0, ..., M-1` in a ring, `M` odd. `u` moves `k` to `k+1`, and `g` moves `k` to `k/2` modulo `M`. `x` leaves the even cards alone and moves each odd card two places on, the last one, `M-2`, to `1`.
  - *The step that breaks.* `g u^2 g^(-1) = u` exactly, and `x u^2` and `u^2 x` disagree on exactly three cards, `M-4`, `M-2` and `M-1`. But `x u` and `u x` disagree on all cards except `M-1`. As `M` is odd, `u` is
    a power of `u^2`. So a shuffle `y` that commutes with `u^2` commutes with `u`, and it differs from `x` on at least `(M-1)/2` cards.
  - *What it means.* All wrong cards sit at one seam of the ring. A proof for shuffles that heals `x` first, and then uses the seed without errors, breaks here.
  - *What would revive it.* A group `V` whose generators control all its copies at once, as in the hotel, so that no such seam can exist.

## Does the group of programs map onto the infinite dihedral group?

Not for a natural choice of the bijection `beta`: see `gem-hotel-programs-have-only-tiny-quotients` (not reviewed when this was written). For a general `beta` it is not decided. Notation of `hotel-with-eleven-moves-has-no-matrix-imitation`: `A` is generated by `S = {z, f, f', iota, z_+, f_+, f'_+, iota_+}`, and `b_+`, `b_-` run `b` in the
rooms `k >= 0`, or `k < 0`. Let `N` be the normal subgroup of `A` generated by all `b_+`, `b in A`.

**Reduction.** `A/N` is generated by the images of `f` and `f'`, and every homomorphism `pi` from `A` onto the infinite dihedral group `D` kills `N`. So `A` maps onto `D` exactly if
`f'f`, the move from each room to the next, has infinite order modulo `N`.

*Proof.* First, `N` contains `b_- = f b_+ f` and `z = z_+ z_-`. It contains `iota`: for `k, l >= 0` the three lamps `beta(k,l)t`, `klt`, `k(-1-l)t` form a triple, these triples fill `T`,
`iota` swaps the first two and `f_+` the last two in each. So `iota f_+ iota = f_+ iota f_+`, and `iota` is conjugate to `f_+`. This gives the first claim.

Let `P` be the group of all `pi(b_+)`. It is generated by elements of square 1, and it commutes with `pi(f) P pi(f)`, the group of all `pi(b_-)`. If `P` contained a translation other than 1,
so would `pi(f) P pi(f)`. Then `P` would consist of translations, and as it is generated by elements of square 1, it would be trivial. So `P` is trivial or `P = {1, r}` with a
reflection `r`. Suppose the latter. Only `1` and `r` commute with `r`.
- `pi(f) r pi(f)` commutes with `r`, so it is `r`, and `pi(f)` is `1` or `r`.
- Let `s in S` with `pi(s_+) = r`. `f' s_+ f'` runs `s` in the rooms `k <= 0`, so it meets `s_+` only in room `0`, where both run `s`, and the two commute. So `pi(f')` is `1` or `r` as well.
- `(s_+)_+ = iota s_- iota` for `s = z, f, f', iota`. If `pi(s_+) = 1` for these four, then `pi` kills all eight `s_+`, and `P` is trivial. So `pi(s_-) = r` for one of them, and
  `pi(iota) r pi(iota)` lies in `P`. So `pi(iota)` is `1` or `r`.
- `z` commutes with all programs, so `pi(z) = 1`.

So the image of `pi` is contained in `{1, r}`, a contradiction. Hence `P` is trivial and `pi` kills `N`.

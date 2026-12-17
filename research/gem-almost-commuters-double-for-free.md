---
rg: 2
id: gem-almost-commuters-double-for-free
kind: claim
title: Among shuffles, those that disagree with given moves on at most 3k+8 cards are at least twice as many as those that disagree on at most k cards, so plain counting of almost-commuters never sees a hidden switch
distinct_from:
  gem-nested-conjugate-commuters-agree-at-some-zoom: "That is an upper bound for the growth between two scales, for every distance: at some scale the numbers agree up to a factor |M|^(1/J). This is a lower bound, for shuffles: between scales k and 3k+8 there is always a factor 2, whatever the moves are."
  gem-switch-models-larger-than-any-power: "There a doubling is caused by switches of the group, and it bounds the size of a model from below. Here the doubling is caused by a small corner of the cards and says nothing about the group."
  gem-almost-commuting-is-not-near-commuting: "That gives one matrix or shuffle that nearly commutes and is far from everything that commutes. This counts all of them."
---
**In plain words.** A tempting proof counts the shuffles that nearly commute with a list of moves. A hidden switch `x` would double this number, while the number should hardly change when "nearly" is relaxed a little. The second half is
false: relaxing "nearly" from `k` wrong cards to `4k` at least doubles the number, as soon as `k >= 8` and one of the moves moves at least `k + 4` cards, because one can stir a small corner of the cards at will.

**Setting.** `s_1, ..., s_r` are shuffles of `N` cards. For a whole number `k >= 0` let `C(k)` be the set of all shuffles `q` such that `q s_i` and `s_i q` disagree on at most `k` cards, for every `i`.

**Statement 1.** If one of the `s_i` moves at least `k + 4` cards, then `|C(3k+8)| >= 2 |C(k)|`.

So under this condition, for `k >= 8`, the set `C(4k)` is at least twice as large as `C(k)`.

**Statement 2 (what survives).** Let `K` be a finite group with a bi-invariant distance `d`, let `s_1, ..., s_r, t, x` be elements of `K`, let `w_1, ..., w_r` be words in the `s_i` with at most `L` letters, evaluated in `K`, and let `o >= 0` with
`d(t s_i t^(-1), w_i) <= o` and `d(x w_i, w_i x) <= o` for all `i`. Fix `D > 0`. For `e >= 0` let `P(e)` be the largest number of elements of `K` with mutual distances at least `D`, each of them with `d(q s_i, s_i q) <= e` for all `i`. If
`d(x s_i, s_i x) >= 4D` for some `i`, then

    P(Le + 3o) >= 2 P(e)   for all e < D.

So a hidden switch does double the number of almost-commuters that are far apart from each other. The small corner of Statement 1 plays no role here, because stirring it moves only few cards.

**Proof:** `gem-almost-commuters-double-for-free-pf`.

## Attempts
- **"If the numbers of almost-commuters of `S` and of its smaller copy agree, a switch cannot hide."** The seed is `t S t^(-1) = f(S)` inside `S`, and `x` commutes with `f(S)` but not with `S`.
  - *Plain counting.* The plan needs a scale where the number grows by a factor below 2 when `k` is replaced by `Lk`. By Statement 1 there is none for `L >= 4` and `k >= 8`, for any `S`, as long as some generator moves at least `k + 4` cards. If all of them moved fewer, `S` would be nearly invisible.
  - *Counting only what is far apart.* By Statement 2 the switch doubles `P`. To get a contradiction one needs the opposite for imitations of the group without the switch: at some scale `e` between the error and `D`, `P(Le + 3o) < 2 P(e)`.
    For `S` the integers and `f` doubling this is false, since the group with the switch is sofic (`gem-centralizer-seed-forces-metric-growth`).
  - *For arbitrary distances on finite groups* it is false for every weakly sofic `S`: then the group with the switch is weakly sofic (`gem-glue-is-free-for-weak-soficity`).
  - *What would revive it.* For shuffles or matrices, a group `S` with a reason why `P` does not double, and that reason has to use `S`. We have no candidate. The two numbers have to be compared directly: bounds by coding theory for `P(e)` and `P(Le)`
    are off by far more than a factor 2.

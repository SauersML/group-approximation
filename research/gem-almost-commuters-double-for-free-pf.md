---
rg: 2
id: gem-almost-commuters-double-for-free-pf
kind: route
title: Stir k+4 cards that one of the moves does not leave alone; a random stirring breaks more than k of the old agreements
target: gem-almost-commuters-double-for-free
requires: []
---
Shuffles act on cards from the left, `(ab)(v) = a(b(v))`. The number of cards on which two shuffles disagree does not change when both are multiplied by the same shuffle, from the left or from the right.

## Statement 1

Let `s = s_i` move at least `m = k + 4` cards. Let `T` be a set of `m` cards moved by `s`, and `H` the group of all shuffles that leave every card outside `T` alone.

**C(k)H lies in C(3k+8).** Let `a` be in `C(k)` and `b` in `H`. Then `ab` and `a` disagree on at most `m` cards. So for every `j` the shuffles `ab s_j` and `s_j ab` disagree on at most `m + k + m = 3k + 8` cards.

**C(k)H has at least 2|C(k)| elements.** Suppose not. `C(k)H` is a union of cosets `aH`, and more than half of its elements are in `C(k)`. So there is one coset `aH` in which more than half of the elements are in `C(k)`. Choose `b` in `H` at random, all
with the same chance. For a card `v` in `T` consider the event `ab s(v) = s ab(v)`, that is `b(s(v)) = a^(-1) s a (b(v))`.

- If `s(v)` is outside `T`, then `b(s(v)) = s(v)`. So `b(v)` has to be one particular card, which has chance at most `1/m`.
- If `s(v)` is in `T`, then `s(v)` is not `v`, as `s` moves `v`. When `b(v)` is known, `b(s(v))` has to be one particular card, and it is spread evenly over the other `m - 1` cards of `T`. The chance is at most `1/(m-1)`.

So on average this happens for at most `m/(m-1) <= 4/3` cards of `T`. The chance that it happens for 4 or more cards is at most `1/3`. So with chance at least `2/3` the shuffles `ab s` and `s ab` disagree on at least `m - 3 = k + 1` cards of `T`, and then `ab` is
not in `C(k)`. But `ab` is in `C(k)` with chance more than `1/2`, a contradiction. []

## Statement 2

Let `c_1, ..., c_P`, `P = P(e)`, be elements with mutual distances at least `D` that commute with all `s_i` up to `e`. We show that the `2P` elements `c_j` and `x c_j` have mutual distances at least `D`, and that all of them commute with all `w_i` up to `Le + o`.

*Far apart.* `d(x c_j, x c_l) = d(c_j, c_l)`. Suppose `d(x c_j, c_l) < D`. Then `d(x, y) < D` for `y = c_l c_j^(-1)`, and `y` commutes with each `s_i` up to `2e`. So `d(x s_i, s_i x) < 2D + 2e < 4D` for all `i`, against the assumption.

*Nearly commuting.* `c_j` commutes with a word of `L` letters up to `Le`, one letter at a time, and `x` commutes with `w_i` up to `o`.

*Back to the s_i.* `w_i` is within `o` of `t s_i t^(-1)`. So all `2P` elements commute with `t s_i t^(-1)` up to `Le + 3o`. Conjugation by `t` keeps distances and turns them into `2P` elements that commute with the `s_i` up to `Le + 3o`. []

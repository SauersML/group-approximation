---
rg: 2
id: gem-no-ranking-of-lists-can-replace-the-game
kind: claim
title: Lists of matrices can climb one label at a time, up to a loss of share 1/N, and be back at the start after N steps, so no ranking of lists can replace the game in the hotel proof
distinct_from:
  gem-hotel-proof-with-a-fixed-point: "That page replaces the minimax theorem by Brouwer's theorem and reports that repeating the step gave no contradiction. This page shows why repeating, or taking the best list, cannot work when only the size of the losses is known."
---
Words (list, label, full, symmetric, honest, forms, best of six) as in `notes/short-proof/short.tex`, the proof of `hotel-with-eleven-moves-has-no-matrix-imitation`. The weights, the honesty of the labels and the one falling corner have been checked by a second reader (another AI agent of the project), who agrees.

**Statement.** Let `N >= 2`, let `k` satisfy `k^2 N >= 2^(N-1)`, and let `d = kN`. There are full, symmetric, honest labelled lists `X_0, X_1, ..., X_(N-1)` of `d x d` matrices, with `X_N = X_0`, such that for every `t`:

1. Let `H(X_t)` be the list of all products of six members of `X_t`, each with a label that is one higher than the best of the six. Then `H(X_t)` and `X_(t+1)` have the same forms after the labels of members of total weight `1/N` have been changed.
2. If every move acts by a unitary matrix that is a number on each of `N` fixed corners, then no move disturbs any `X_t`.
3. With `sigma = 1`, the list `X_(t+1)` beats `X_t` in the game of the paper: it wins on a share `1 - 1/N` and loses on a share `1/N`.

**Consequence.** Let `e >= 1/N`. There is no map `S` from such lists to an ordered set with `S(X') > S(X)` whenever `X'` agrees with `H(X)` up to a change of labels on a share `e`. For then `S(X_0) < S(X_1) < ... < S(X_N) = S(X_0)`. So the proof cannot be finished by choosing a list with the largest score, whatever the score is, if all that is used of the losses is their size. Since `N` may be as large as about `2 log_2 d`, this holds as long as the losses are not smaller than about `1/log d`.

**Proof.** Cut the `d` coordinates into `N` corners of size `k`, numbered by `a` modulo `N`. Let `X_t` consist of all `E_pq / sqrt(k)` with `p, q` in the same corner. In the corner `a` the label is the remainder of `t + a` modulo `N`, one of `0, ..., N-1`.

*Full and symmetric.* The sum of `E_pq E_qp / k` over all pairs in one corner is the projection to this corner. And the adjoint of `E_pq` is `E_qp`, which has the same label.

*Honest.* With the normalized trace, `<E_pq, r> = r_pq / d` and `|r|^2 = (1/d) sum |r_pq|^2`. So the condition holds as soon as `2^j / (k d^2) <= 1/d`, that is `2^j <= k d = k^2 N`, for all labels `j <= N-1`.

*Products.* A product of six members is `0` unless all six lie in the same corner and form a path `p_0, p_1, ..., p_6`. Then it is `E_(p_0 p_6)` times `k^(-3)`. For given ends there are `k^5` paths, so together they contribute to the form as much as the one matrix `E_(p_0 p_6) / sqrt(k)`. All six labels are equal, so the new label is one higher. This is `X_(t+1)`, except in the corner with `t + a + 1 = 0` modulo `N`, where the label should fall from `N` to `0`. This corner has the weight `1/N`.

*Not disturbed.* Conjugation by a matrix that is a number on each corner leaves every `E_pq` with `p, q` in one corner alone.

*The game.* The product of a member of `X_t` and one of `X_(t+1)` is `0` unless they lie in the same corner, and a corner has the total weight `1/N`. The label of `X_(t+1)` is higher in all corners but one. END.

**What it means for the hotel.** These lists live in the imitation that sends every move to `1`, so this is a statement about the method and not about the group. A score can come back only if more than the size of the losses is known: errors that are small for the worst vector (then one can count dimensions), losses below `1/log d`, or losses that always hit the same corner. Otherwise one needs a mixture of lists. Among `X_0, ..., X_(N-1)` the unbeaten player is the mixture of all of them with equal weights: `X_t` wins against `X_s` by `1 - 2D/N` if `D`, the remainder of `t - s`, is not `0`, and these numbers add up to `0`.

## Attempts
**Climb, but always beat the average of all earlier lists.** In a general fair game this can go on for ever, too. Let the players be the points of the disc of radius `sqrt 2` in the plane, and let `Z` win `F(X,Z) = x_1 z_2 - x_2 z_1` against `X`. Suppose the average `M_t` of the first `t` players has length `1`. Turn `M_t` by the angle whose sine is `1/(2t+2)` to get `M_(t+1)`. The new player `Z = M_t + (t+1)(M_(t+1) - M_t)` lies in the disc, since its parts along `M_t` and across it are at most `1` and equal to `1/2`. It wins `1/2` against `M_t`, and `M_(t+1)` is the new average. Yet the centre of the disc is unbeaten. What repairs it is to weight the earlier players by their success and not equally, see `gem-nearly-unbeaten-hand-without-minimax`.

**One number that grows with every hidden switch.** The plan: find a bounded quantity for lists of matrices that goes up by a fixed amount whenever a switch is hidden, and changes little when the list changes little.
- *The step that breaks.* The lists above can climb and come back, if a share of `1/N` is lost each time. So no score, continuous or not, can go up at every hidden switch when all that is known of the losses is that they are small.
- *A second obstacle, for the proof that the number grows.* Suppose each step of that proof also holds for infinite matrices with a trace. Every countable group lives there without errors, so the number would grow for ever
  although it is bounded. So some step must use that the matrices are finite.
- *An example.* Entropy changes by up to about `log d` times the change of the list, so small losses are not small for it.
- *What gets around it.* A game, in which A may beat B, B beat C and C beat A; or a list that is its own child (`gem-list-that-is-its-own-child`).

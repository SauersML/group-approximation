---
rg: 2
id: gem-one-switch-heights-read-off-afterwards
kind: claim
title: In the fixed point proof for the hotel group the lists need no generations beforehand, and one switch with one check is enough
distinct_from:
  gem-each-matrix-family-has-a-later-quieter-child: that step has generations and a fineness condition built into the families, two switches and two checks; here families are plain lists, the generations are defined after the fixed point is found, and one switch and one check do it.
  gem-one-parent-or-no-labels-is-not-enough: that shows that four patterns are needed if fineness with a fixed constant must pass from a family to its child; here no such condition is asked, and two patterns are enough.
---

Words, and everything not repeated here, as in `gem-each-matrix-family-has-a-later-quieter-child` and `gem-list-that-is-its-own-child`: the fixed point, the two
parents, the fact that the fixed list is quiet, and the bound for rows of three are theirs. New are only the two points in the title.

**Statement.** Fix a term of a model of the hotel group, with `d x d` matrices. Let `h = 1/100`, `n >= 10^6` and `n >= 1600 K`, where `K` is the constant of "copies are free". With the version of that lemma in
`gem-hotel-proof-with-a-fixed-point` (`s_+` in place of `s_inf`) `K = 201`, so `n = 10^6` is enough and is the only number to choose besides `h`. Call a list a *plain family* if it is full
and symmetric; it counts only through its form `Q(r) = sum_u |<u,r>|^2`. Let `x_I` be `1` or the switch in room 0 (two patterns), `w` the matrix of the check in room
0, `t = 1` for the first pattern and `-1` for the second, and `P_I m = (m + t w m w)/2`. The child of `X` is
- `Y_i` = mixture of the `n` lists `p_j L_i X`, `1 <= j <= n`, with zeros in the place `j = i`;
- `C_i` = all `P_I(v1 v2 x_I)/2` and all `P_I(x_I v1 v2)/2`, `v1, v2` in `Y_i`, both `I`;
- `V` = mixture of the `sigma p_i C_i`; `X'` = `sqrt(1-h) V` and the matrix `y = sqrt(1 - (1-h)D)`, `D = sum_{u in V} u u*`.

Then:
1. some plain family `X` has the same form as `X'`;
2. each such `X` is the union of lists `X_0, X_1, ...` (generation `t` = members of `X_t`) such that `X` and `X'` have the same form in every generation, if `y` gets
   generation 0 and a product of `v1, v2` and `x_I` gets `1 + max` of the generations of `v1` and `v2`;
3. such an `X` cannot exist at late terms. So the hotel group has no model.

**Status.** Open claim with a written proof, below in short and in full in `research/artifacts/drafts-1217/gem-one-switch-heights-read-off-afterwards-draft.md`. Several other AI agents of the project
have read the full text line by line and found no gap. No route yet, as this text leans on pages without a reviewed proof. A text with the hotel and the matrices included, which leans on no other page, is the
draft of `gem-cheap-copies-and-a-hidden-switch`.

**What the switch is for.** Two parents could double the crowd from one height to the next. The switch sorts the children into two separate halves and pays for that: the factor is `1-h`, and every family
tree ends. Without the switch it is `2(1-h)`, and a tree need not end.

## Proof
**1.** Plain families form a compact convex set of forms on the `d^2`-dimensional space of matrices: "full" and "symmetric" are linear, and `Q(r) <= |r|^2` as `|X| = 1`. The list `(1)` is
one. `X'` is full and symmetric, and its form is a continuous function of that of `X`. Brouwer's theorem in finite dimension.

**2.** Fix such an `X`. Its filler `y` is computed once and then stays the same; only `F` below is repeated. Let `F(Q1,Q2)` be the form of `V` when `v1` runs through a list with form `Q1` and `v2` through one with form `Q2`. It is linear and monotone in both. With `f` the form of
`y` we have `Q = f + (1-h)F(Q,Q)`. Put `Q_0 = 0` and `Q_{t+1} = f + (1-h)F(Q_t,Q_t)`. By induction `Q_t <= Q_{t+1} <= Q`, and all `Q_t` are symmetric.

*`Q_t` tends to `Q`.* Suppose `Q(r) - Q_t(r) <= N|r|^2` for all `r`; for `t = 0` this is true with `N = 1`, as `sum |<u,r>|^2 <= sum |u|^2 |r|^2 = |r|^2`. By monotonicity `Q - Q_{t+1} <= (1-h)(F(Q-Q_t,Q) + F(Q,Q-Q_t))`.
In the first term add up over `v1` first and then over `v2`. For the products `v1 v2 x_I`:
`sum |<v1 v2 x_I, P_I r>|^2 = sum_{v2} sum_{v1} |<v1, (P_I r) x_I v2*>|^2 <= N sum_{v2} |(P_I r) x_I v2*|^2 <= N |P_I r|^2`, and the same for `x_I v1 v2`. Moves, averages and
mixtures keep the bound `N`. The factor is `1/4`, and there are two kinds of products, so the term is at most `(N/2)(|P_1 r|^2 + |P_x r|^2) = (N/2)|r|^2`. The second term is bounded in
the same way. So `Q - Q_{t+1} <= (1-h)N |r|^2`, and `N` goes to 0. (Two parents cost 2, the two patterns bring 2, and the filler decides.)

So `Q` is the sum of the forms `Q_{t+1} - Q_t >= 0`. Let `X_t` be a list with this form, and replace `X` by the union of the `X_t`; its form, and so everything built from it, stays the same. The members of `X'` of generation at most `t` have the form
`f + (1-h)F(Q_t,Q_t) = Q_{t+1}`, which is the form of `X_0, ..., X_t` together.

**3.** *Quiet.* As in the pages named above `E(V)^2 <= (4K/n)E(X)^2 + o(1)` and `E(X')^2 <= (1 + 1/h)E(V)^2`, so `E(X)^2 = E(X')^2 <= (404K/n) E(X)^2 + o(1)`, and `E(X) -> 0`.
Let `Y` be the mixture of `p_1 X, ..., p_n X` and `H` the list of all `v1 v2 x_I/2` and `x_I v1 v2/2` with `v1, v2` in `Y`. Then `|Y_i - Y| <= n^(-1/2) + o(1)`, and `P_I` changes nothing up
to `o(1)`, so `|C_i - H| <= 2 n^(-1/2) + o(1)`, member by member and with equal generations.

*Twice the same draw.* Draw `v, u` from `X` with probability `|(sigma u)v|^2`. Exchanging `(v,u)` with `(u*,v*)` changes no probability, so `u` is later than `v` with probability at most
`1/2`. By 2 we may draw `u` from `X'` instead. The part of `V` gives at least `1-h` times: the probability that `u` is later than `v` for `u` in `H`, `v` in `Y` and weights `|uv|^2`, minus
`4 n^(-1/2) + o(1)`.
- For `u = x_I v1 v2/2` (half of the weight) this is a row of three, and `v` is strictly later than both `v1` and `v2` with probability at most `7/16`. So `u` is later with probability at least `9/16`.
- For `u = v1 v2 x_I/2` add up over `v1`. What is left, `|v2 x_I v|^2`, is symmetric under `(v2,v) -> (v*,v2*)`. So `u` is later with probability at least `1/2`.

Together at least `0.99 (17/32 - 0.004) - o(1) > 0.52`. But it is at most `1/2`. Contradiction.

## Where finite size is used
In one line: Brouwer's theorem. That the weights of all generations add up to 1 is true in any dimension, because `Q_t` climbs to `Q`.

## Attempts
- **No filler, `h = 0`.** Then `N` need not go to 0: a part of the list may have ancestors in every generation, and generations are not defined there. With two switches the
  factor would be `1/2` in place of `1-h`.
- **One parent.** Then no filler is needed for `N`, but the draw gives nothing, see `gem-one-parent-or-no-labels-is-not-enough`.
- **Rank in place of length, or a general distance on finite groups.** Perpendicular parts and the trace are used in every step. Nothing here helps for these.

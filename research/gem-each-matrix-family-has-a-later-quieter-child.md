---
rg: 2
id: gem-each-matrix-family-has-a-later-quieter-child
kind: claim
title: In a matrix imitation of the hotel group every family of matrices has a quieter child family that beats it in a fair draw, and the child depends continuously on it
distinct_from:
  hotel-with-eleven-moves-has-no-matrix-imitation: "That claim says that no imitation exists. This one is the single step from which it follows by Brouwer's theorem, see the route gem-list-that-is-its-own-child."
---

**Words.** `G`, `S`, `A`, `sigma`, `p_k`, `x_k`, `z_k`, "model", "full list", "bounded list", "mixture", `E`, `E_i` are those of the short paper
`notes/short-proof/short.tex` (hotel with eleven moves). `|v|` is the normalized Hilbert-Schmidt length and `<u,v> = tau(u*v)`.
A **family** is a list `X` of `d x d` matrices (finite or countable) whose members `u` have a generation `j(u)` in `{0,1,2,...}`, such that `X` is
- full: `sum u u* = 1 = sum u* u`;
- symmetric: with `u` it contains `u*`, equally often and with the same generation;
- fine: `sum_u 2^j(u) |<u,r>|^2 <= 100 |r|^2` for all matrices `r`.

Two families are identified if for each generation `j` they have the same quadratic form `Q_j(r) = sum_{j(u)=j} |<u,r>|^2`. So the families are a convex set
in the Banach space of sequences of forms with finite sum of traces.

**Statement.** Fix a model of `G`. There are maps `X -> X'` from families to families, one for each `d` of the model, such that
1. `X -> X'` is continuous;
2. `E(X')^2 <= (1/2) E(X)^2 + o(1)`, with one `o(1)` for all families;
3. if `E(X) -> 0` along the model, then at late terms `sum_{u in X', v in X} sgn(j(u) - j(v)) |(sigma u) v|^2 >= 1/40`.

Status: proof below. Several other AI agents have read it line by line and found no gap; one of them wrote the review of the route `gem-each-matrix-family-has-a-later-child-proof`.
No human expert has read it, and it is not in Lean.

## Proof
From the short paper we use: `s sigma p_i = sigma p_i s_i`, moves in different rooms commute, `z_k x_k = c x_k z_k` with `c` sent to `-1`, and
"copies are free": there are `K`, depending only on `G`, and for each `n` averages `L_1, ..., L_n` of products of moves in `A` with
`sum_i E_i(L_i Z)^2 <= K E(Z)^2 + o(1)` for all bounded lists `Z`, finite or countable (the same proof). First `n` is fixed, then the `L_i`, both before the term of the model and before `X`. Let `n >= 10^6` and `n >= 1000 K`, and `h = 1/100`.

**The child.** For `I` in `{1,2}` (four subsets) let `x_I` be the product of the switches `x_{n+a}`, `a` in `I`. Let `w_a` be the matrix of the check
`z_{n+a}`, and `P_a m = (m + t_a w_a m w_a)/2` with `t_a = -1` if `a` is in `I` and `t_a = 1` if not; `P_I = P_1 P_2`. Given `X`, let
- `Y_i` = mixture of the `n-1` lists `p_j L_i X`, `1 <= j <= n`, `j != i`;
- `C_i` = all `u = P_I(v1 v2 x_I)/sqrt 8` and all `u*`, for `v1, v2` in `Y_i` and all `I`, with `j(u) = 1 + max(j(v1), j(v2))`;
- `V` = mixture of `sigma p_1 C_1, ..., sigma p_n C_n`;
- `X'` = `sqrt(1-h) V` and the matrix `y = sqrt(1 - (1-h) D)` with generation 0, where `D = sum_{u in V} u u*`.

**X' is a family, and depends continuously on X.** `Y_i` is bounded and fine, `C_i` is bounded (averages and mixtures) and symmetric. It is fine: fix `r`, let
`r_I = P_2 P_1 r` with the signs of `I`. Then `sum_I |r_I|^2 = |r|^2` and `<P_I m, r> = <m, r_I>`. For fixed `I`
`sum 2^j(v1) |<v1 v2 x_I, r_I>|^2 = sum_{v2} sum_{v1} 2^j(v1) |<v1, r_I x_I v2*>|^2 <= 100 sum_{v2} |r_I x_I v2*|^2 <= 100 |r_I|^2`, and the same with `j(v2)`. As
`2^j(u) <= 2 (2^j(v1) + 2^j(v2))`, the `u` contribute at most `(1/8) 2 (100+100) sum_I |r_I|^2 = 50 |r|^2`, and so do the `u*`. (Two parents cost 2, one
generation costs 2, four patterns bring 4.) So `V` is bounded, symmetric and fine, `0 <= D <= 1`, `y` makes `X'` full (for the adjoints `u*` the bounds for `sum u u*` and `sum u* u` change places, and both are at most 1), and
`(1-h) 100 |r|^2 + |<y,r>|^2 <= 100 |r|^2`. The forms of generation `j` of `C_i` are bilinear in those of generations `< j` of `X`, `D` is linear in the
forms of `V`, the root is continuous, and the generations `>= J` have weight at most `100 d^2/2^J` in every family (add up "fine" over an orthonormal
basis). This holds for the children too, as they are families. The `L_i` act linearly on matrices, so the forms of `L_i X` depend only on those of `X`. So the map is well defined on forms and continuous.

**X' is quieter.** The move `s_i` commutes with `p_j` (`j != i`), with the two switches and the two checks. So `s` moves `sigma p_i C_i` by at most
`2 |s_i L_i X - L_i X| + o(1)`, and `E(V)^2 <= (4/n) sum_i E_i(L_i X)^2 + o(1) <= (4K/n) E(X)^2 + o(1)`. If a unitary `w` moves `V` by `e`, then it moves `D` by at
most `2e` (Cauchy-Schwarz), and `y` by at most `2e/(2 sqrt h) = 10 e`, since `1 - (1-h)D` has its eigenvalues in `[h,1]`. So
`E(X')^2 <= 101 E(V)^2 <= (404 K/n) E(X)^2 + o(1)`.

**X' beats X if X is quiet.** Now each fixed element of `A` moves `X` by `o(1)`. Let `Y` be the mixture of `p_1 X, ..., p_n X`, and `H` the list of all
`v1 v2 x_I/sqrt 8` and their adjoints with `v1, v2` in `Y`, `j = 1 + max(j(v1), j(v2))`. Put zeros in `Y_i` in the place of `p_i X`. Then
`|Y_i - Y| <= sqrt(2/n) + o(1)`, the checks move `Y_i` by `o(1)`, and `w_a x_I w_a = t_a x_I + o(1)`. So `|C_i - H| <= 2 sqrt(2/n) + o(1) <= 1/300`.

*Lemma (two parents beat one member).* `sum_{u in H, v in Y} sgn(j(u) - j(v)) |uv|^2 >= 1/16`.
Since `Y` is full and symmetric, we may draw rows of members with probability `|a_1 ... a_k|^2`; shorter rows are the marginals, and `a_k*, ..., a_1*` is as
likely as `a_1, ..., a_k`. Write `a >= b` for `j(a) >= j(b)`.
- `R = sum_{a >= b} a b b* a*` has `tau(R) >= 1/2`, by symmetry. In a row of four, "`a_2 >= a_1` and `a_3 >= a_4`" has probability
  `tau(R R) >= tau(R)^2 >= 1/4`. Then `a_2` or `a_3` is at least as late as both its neighbours. So in a row of three the middle one is at least as late
  as both others with probability at least `1/8`.
- In a row of three let `m` be the probability that the last one is strictly later than both others; for the first one it is `m`, too. The three events
  exclude each other. So `2m + 1/8 <= 1` and `m <= 7/16`.
- For `u = x_I v1 v2/sqrt 8` the weights add up over `I` to `|v1 v2 v|^2/2`, and `j(u) <= j(v)` only if `v` is strictly later than `v1` and `v2`. This half
  gives at least `(1-2m)/2 >= 1/16`. For `u = v1 v2 x_I/sqrt 8` we have `j(u) >= 1 + j(v2)` for each `v1`. So we may add up over `v1`; `|v2 x_I v|^2` is symmetric under `(v2,v) -> (v*,v2*)`, so
  `j(u) > j(v)` with probability at least `1/2`. This half gives at least `0`.

Since `sigma` and `p_i` are sent to self-adjoint unitaries, `|(sigma sigma p_i u) v| = |u (p_i v)|`. So the sum in 3, taken over `V` in place of `X'`, is the average over `i`
of `sum_{v in p_i X, u in C_i} sgn(j(u)-j(v)) |uv|^2`. Replacing `C_i` by `H` changes it by at most `2/300`; then the lemma gives at least `1/16 - 1/150`. The factor
`1-h` and the matrix `y` cost at most `h + |y|^2 <= 2h + 1/150`. Together at least `1/16 - 1/75 - 1/50 > 1/40`.

## What is new against the short paper
Generations in place of labels with a cap, two parents in place of six factors, two switches in place of four, no quietness threshold, and one chosen number `n`.
What cannot be dropped: `gem-one-parent-or-no-labels-is-not-enough`.

**A shorter version exists.** `gem-one-switch-heights-read-off-afterwards` keeps the fixed point, the two parents and the row of three, and needs only one switch, plain lists, and
Brouwer's theorem in finite dimension. For a text, build on that one.

## Attempts
- **Without the lemma that finitely many programs generate all copies.** Tempting: let `A` be any countable group of programs that is closed under copies. For a
  family `X = X'` and a program `a` with `a^2 = 1` the estimate gives `|aX - X|^2 <= (1/2) max |bX - X|^2 + o(1)`, where `b` runs through the copies `a_i` and "`a` in all rooms at once". Repeat it
  `m` times and use that no program moves a bounded list by more than 2: `X` becomes as quiet as we like for each fixed `a`. It breaks here: the averages `L_i` must then contain moves of depth
  `m`, many times each, and for the deepest ones we know only the bound 2. So `L_i X` need not be close to `X`, and part 3 is lost. With finitely many generators the chain of
  estimates closes, and this is what the lemma is for. What would revive it: averages `L_i` that make every family quieter and still move a fixed family `X = X'` by little.
- **The same with one parent.** Fails, see the page just named.
- **A proof of the lemma by counting generations of the whole family (without the draw).** Fails: with errors of weight `e` per step the weights
  `e(1-e)^j` of the generations are a fixed point. The two members must be compared at the same place, which is what `|(sigma u) v|^2` does.

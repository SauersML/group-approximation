---
rg: 2
id: local-rules-over-thompsons-group-t-force-fair-coins-proof
kind: route
title: A current makes one mean value vanish, exchangeability turns it into a variance, and expansion supplies the current
target: local-rules-over-thompsons-group-t-force-fair-coins
requires: []
---
`(hz)(g) = z(h^-1 g)` is the action on configurations. By rule 1, `x(g) = X(g0)` for a colouring `X` of `I`, and `h` acts by `(hX)(i) = X(h^-1 i)`.

## Every homogeneous solution is fair
**(a) The laws of X.** Let `X` be a random colouring of `I` with `T`-invariant law. `F` acts on the dyadic points of `(0,1)` and carries every increasing `k`-tuple to every other one. So the law of `(X(t_1), ..., X(t_k))`, `0 < t_1 < ... < t_k < 1`, depends only on `k`. For an increasing infinite sequence this is
spreadability, and by Ryll-Nardzewski the sequence is a mixture of independent coins with a common random bias `q`. So for every `k` the law of `k` coins is the mixture of the `k`-th powers, with one law of `q` for all `k`. A finite subset of `I` can be rotated into `(0,1)` by an element of `T`. So the law of `X` is a mixture of
the product measures `P_q`, `0 <= q <= 1`.

**(b) The mean of the current.** In a homogeneous solution the law of `f(g,u)` does not depend on `g`. So the left side of rule 2 has mean 0, and `P(x(g) = x(gs)) = 1/2`. The points `g0` and `gs0` are different. By (a) the probability is the mean of

    q^2 + (1-q)^2 = 1/2 + (2q-1)^2 / 2.

So `q = 1/2` almost surely, and `X` consists of independent fair coins.

## A homogeneous solution exists
Let `P` be the law of independent fair coins on `Y = {0,1}^I`, and `y(X) = +1` if `X(0) = X(s0)`, else `-1`. Its mean is 0.

**(c) No invariant mean on I.** All dyadic arcs `[a,b)` other than the circle are carried to each other by `T`. An invariant mean would give the same value to `[0,1/2)`, `[0,1/4)` and `[1/4,1/2)`, so 0, and then 0 to the circle.

**(d) Spectral gap.** The functions `X -> (-1)^(sum of X(i), i in E)`, `E` finite and not empty, are an orthonormal basis of the functions in `L^2(Y,P)` with mean 0, and `T` permutes them as it permutes the sets `E`. Suppose there are almost invariant unit vectors. Their squared absolute values are almost invariant probability
measures on the set of all `E`. Replace each `E` by the uniform measure on its elements: this gives almost invariant probability measures on `I`, so an invariant mean, against (c). So there is `k > 0` such that for every measurable `D` in `Y` some `u` in `S` has `P(uD - D) >= k P(D) (1 - P(D))`.
By iteration: for every `M` there is a ball `B` in `T` such that for all measurable `D`

    P(BD) >= M P(D)   if P(D) <= 1/(2M),   and   1 - P(BD) <= (1 - P(D)) / M   if P(D) >= 1/(2M).              (*)

For as long as the measure is below 1/2, each step multiplies it by at least `1 + k/2`; from 1/2 on, each step multiplies the measure of the complement by at most `1 - k/2`.

**(e) Tokens.** Put `2 + y(X)` left tokens and 2 right tokens on every `X` in `Y`. Both sides have total mass 2. Join a left token on `X` and a right token on `bX` for all `b` in `B`. Let `A` be a set of left tokens on the points of `D`, and `N` its set of neighbours, so `|N| = 2 P(BD)`. Then `|A| <= 3 P(D)`, and since every point
outside `D` has at least one left token, `|A| <= 2 - (1 - P(D))`. Take `M = 6`. By (*), `|N| >= 4|A|` if `P(D) <= 1/12`, and `2 - |N| <= (2 - |A|)/3` if `P(D) >= 1/12`.

Such a graph has a measurable matching that covers almost all tokens of both sides. For Cayley graphs this is due to Lyons and Nazarov (Perfect matchings as IID factors on non-amenable groups, European J. Combin. 32 (2011)); for measure preserving group actions see Ł. Grabowski, A. Máthé and O. Pikhurko, https://arxiv.org/abs/1601.02958, Theorem 3.3. The argument is as follows. By a lemma of G. Elek and G. Lippner (Borel oracles, Proc. Amer. Math. Soc. 138
(2010); the form used here is Lemma 3.1 of the paper just named) there are measurable matchings `m_1, m_2, ...` such that `m_n` has no augmenting path of length below `2n`, and `m_(n+1)` is obtained from `m_n` by countably many flips along augmenting paths of length at most `2n+1`. Let `U` be the set of left tokens that `m_n` leaves unmatched; as many right tokens are unmatched, since both sides have mass 2.
Put `A_0 = U`, and let `A_(j+1)` be `U` together with the partners of the neighbours of `A_j`. For `j < n` all neighbours of `A_j` are matched, so `|A_(j+1)| = |N(A_j)| + |U|` and `|U| <= 2 - |N(A_j)|`. The sets `A_j` increase. Their measure grows by the factor 4 as long as they lie over a set of measure at most 1/12,
and after that `2 - |A_j|` shrinks by the factor 3 at each step. So `|U| <= C e^(-cn)`. A flip along a path of length `l` lowers `|U|` and changes `l` edges, so the changes from `m_n` to `m_(n+1)` have measure at most `(2n+1) C e^(-cn)`. The sum of these is finite, and the matchings converge almost everywhere to one that covers almost everything.

**(f) The current.** The matching moves each left token by one of finitely many elements of `T`. A token at the site `g` with the label `b` goes to the site `g b^-1`, whose view is `b g^-1 X`. Move it along a fixed word in `S`, and let `f(g,u)` count the tokens that cross the edge from `g` to `gu`, seen from the configuration `X` at the site `g`, that is from `g^-1 X`. This is a bounded integer current. What leaves a site minus what
arrives is the number of left tokens minus the number of right tokens, `y(g^-1 X)`. And `y(g^-1 X) = +1` exactly if `X(g0) = X(gs0)`. So rule 2 holds for almost every `X`. The map `X -> (x, f)` commutes with `T`, and the image of `P` is a homogeneous solution. The set of configurations that obey the rules is closed, so this is a measure on it. QED

---
rg: 2
id: entropy-of-amenable-actions-adds-up-over-products-proof
kind: route
title: "In a hyperbolic group almost every long word follows large weights from every starting point; so words in commuting groups can be followed at the same time, and few separated points cannot carry them all"
target: entropy-of-amenable-actions-adds-up-over-products
requires: []
---

Notation as in the claim. All generating sets are symmetric. `|g|` is the word length in the group that `g` belongs to, and `d(g,h) = |g^-1 h|`. The norm of a function on a group is its `l^1` norm. An action of `H` on `X` is amenable if for each `η > 0` there is a continuous map `x -> P_x` from `X` to the probabilities on `H`, with the `l^1` norm, such that `|s P_x - P_(sx)| <= η` for all `x` in `X` and all `s` in the generating set; here `(gP)(E) = P(g^-1 E)`. Then `|g P_x - P_(gx)| <= η|g|` for all `g`.

## 1. Words and weights

Let `H` be one of the groups, `A` a finite subset of its ball `B_ℓ`, and let `p_g`, `g` in `A`, be continuous functions `X -> (0,1]` with `sum over g of p_g <= 1`. For a word `w = (g_1, ..., g_k)` with letters in `A` put `[w] = g_k ... g_1` and

    P_w(y)  =  p_(g_k)(y) · p_(g_(k-1))(g_k^-1 y) · ... · p_(g_1)(g_2^-1 ... g_k^-1 y).

- (a) For each `y` the sum of `P_w(y)` over all words of length `k` is at most 1. Sum first over `g_1`, which occurs in the last factor only, then over `g_2`, and so on.
- (b) `P_w([w]x)` is the product of the numbers `p_(g_j)(x_j)`, where `x_0 = x` and `x_j = g_j x_(j-1)`.
- (c) Let `ω(δ)` be the largest value of `|log p_g(y) - log p_g(y')|` for `g` in `A` and `d(y,y') <= δ`. It tends to 0 for `δ -> 0`. If `d(gy, gy') < δ` for all `g` in `H` with `|g| <= kℓ`, then `P_w(y) <= e^(kω(δ)) P_w(y')`.

## 2. Hyperbolic groups: almost all words are good from every starting point

Let `H` be hyperbolic, not elementary, `v > 0` its growth rate, and `(x|y)_g = (d(x,g) + d(y,g) - d(x,y))/2` the Gromov product. Constants called `c`, `C` depend only on `H` and its generating set. We use:

- (i) `e^(vn) <= |B_n| <= C e^(vn)` (the lower bound holds in every group, the upper one is due to M. Coornaert, *Mesures de Patterson-Sullivan sur le bord d'un espace hyperbolique au sens de Gromov*, Pacific J. Math. 159 (1993), 241-270, Théorème 7.2);
- (ii) `d(g,[x,y]) <= (x|y)_g + c` for every geodesic `[x,y]`;
- (iii) if `(x|y)_1 > D`, `D` a whole number, the points at distance `D` from 1 on geodesics from 1 to `x` and to `y` have a distance of at most `c`.

**Lemma 1.** *Let `H` act amenably on `X`, and let `0 < σ < 1`. There is a number `M`, which depends on `H`, its generating set and `σ` only, such that for all large `ℓ` there are a set `A` in `B_ℓ` with `|A| >= e^(vℓ)/2` and weights `p_g`, `g` in `A`, as in section 1, with the following property. For every `x` in `X` and every `k >= 1`, all words `w` of length `k` in `A`, except at most `2^-k |A|^k` of them, satisfy*

    P_w([w]x)  >=  (4M)^-k (2|A|)^(-σk).

*Proof.* *The letters.* Choose `r` with `C e^(-vr) <= 1/2`, and let `A` be the set of all `g` with `ℓ - r < |g| <= ℓ`. By (i) `|B_(ℓ-r)| <= e^(vℓ)/2 <= |B_ℓ|/2`, so `|A| >= |B_ℓ|/2 >= e^(vℓ)/2`.

*The regions.* Let `D` be a whole number, chosen below. For `g` in `A` let `U_g` be the set of all `z` in `H` with `(1|z)_g <= D`: seen from 1, these points lie behind `g`. *Each `z` lies in at most `M` of the sets `U_g`, where `M` does not depend on `ℓ`.* For let `z` be in `U_g` and in `U_(g')`. By (ii) a geodesic `[1,z]` contains points `q, q'` with `d(g,q)` and `d(g',q')` at most `D + c`. So `|q|` and `|q'|` differ by at most `r + 2D + 2c`, and `d(g,g') <= r + 4D + 4c`. Let `M` be the number of elements of the ball of this radius.

*The weights.* Let `P` be a map as in the definition of amenability, for an `η` that is chosen below, and put

    p_g(y)  =  P_y(U_g)/(2M) + 1/(2|A|).

These functions are continuous and at least `1/(2|A|)`, and their sum is at most 1.

*One step.* For `g` in `A` and `x` in `X`

    P_(gx)(U_g)  >=  P_x(g^-1 U_g) - ηℓ,      g^-1 U_g = { z : (g^-1|z)_1 <= D }.

So the number `u(g,x) = 1 - P_(gx)(U_g)` is at most `ηℓ + P_x{ z : (g^-1|z)_1 > D }`. *For each `z` the share of the `g` in `A` with `(g^-1|z)_1 > D` is at most `θ = C' e^(-vD)`.* For then `|z| > D`, and by (iii) `g^-1` has distance at most `|g| - D + c` from the point `t` at distance `D` on a fixed geodesic from 1 to `z`. So there are at most `|B_(ℓ-D+c)| <= C e^(v(ℓ-D+c))` such `g`; divide by `|A|`. Hence for a random `g`, uniform in `A`, the mean of `u(g,x)` is at most `ηℓ + θ`, *for every `x`*.

*Many steps.* First choose `D` so large that `(4θ)^σ <= 1/4`. This fixes `M`. Then let `ℓ` be large, and then `η = θ/ℓ`. Let `g_1, ..., g_k` be independent and uniform in `A`, `x_0 = x`, `x_j = g_j x_(j-1)`. Call `j` *bad* if `u(g_j, x_(j-1)) > 1/2`. Given `g_1, ..., g_(j-1)`, this has probability at most `2(ηℓ + θ) = 4θ`. So for a given set of `t` indices the probability that all of them are bad is at most `(4θ)^t`. There are at most `2^k` sets of indices. So the probability of at least `σk` bad indices is at most `2^k (4θ)^(σk) <= 2^-k`. If `j` is not bad, then `p_(g_j)(x_j) >= 1/(4M)`; if it is bad, `p_(g_j)(x_j) >= 1/(2|A|)`. With (b) this proves the lemma. ∎

## 3. All groups: the average

**Lemma 2.** *Let `H` act amenably on `X`, `a = a(H,S')`, and `ε > 0`. For all large `ℓ` there are weights `q_u`, `u` in `B_ℓ`, as in section 1, with*

    sum over u of q_u(uy)  >=  e^((a-ε)ℓ)      for all y in X.

*So for the products `Q_w` of section 1 and every `x` the sum of `Q_w([w]x)` over all words of length `k` in `B_ℓ` is at least `e^((a-ε)kℓ)`.*

*Proof.* Let `i(ℓ) = inf |F B_ℓ|/|F|` and let `N` be its integer part. By Hall's theorem, for locally finite bipartite graphs, one can give each `y` in `H` a set of `N` elements at distance at most `ℓ` from `y`, such that these sets are disjoint. Elements that were given to nobody stay where they are. This is a map `T: H -> H` with `d(z,Tz) <= ℓ` and all fibres of size at least `N`. Put `T'(z) = T(z^-1)^-1`. Then `T'(z) = u^-1 z` with a `u` in `B_ℓ`, and the fibres of `T'` have at least `N` elements too. Let

    q_u(y)  =  P_y{ z : T'(z) = u^-1 z }.

The sum over `u` is 1. Since `|u P_y - P_(uy)| <= ηℓ`,

    q_u(uy)  >=  P_y{ z : T'(uz) = z } - ηℓ.

For a given `z` the number of the `u` in `B_ℓ` with `T'(uz) = z` is the size of the fibre of `T'` over `z`, so at least `N`. Hence the sum of `q_u(uy)` over `u` is at least `N - ηℓ|B_ℓ|`. Now replace `q_u` by `(1-κ) q_u + κ/|B_ℓ|`, to make it positive. As `(1/ℓ) log N` tends to `a`, the claim follows for large `ℓ` and then small `η` and `κ`. The last sentence follows from (b) by summing over the last letter first. ∎

*Remark.* Lemma 2 alone proves `h(S',X) >= a(H,S')` for every amenable action: compare the points `[w]x` with a largest separated set as in section 4. This is a second proof of the theorem of `amenable-actions-have-entropy-at-least-the-growth-rate`, without a measure.

## 4. The theorem

Let `v_i = v(H_i,S_i)`. Fix `σ`. Take `ℓ` so large that Lemma 1 applies to `H_1, ..., H_m`; let `A_i`, `M_i` and `P^i_w` belong to `H_i`. Then choose `ε` with `0 < ε < (log 2)/(4ℓ)`, and apply Lemma 2 to `H_0` with a length `ℓ_0` that is a multiple of `ℓ`. For `g` in `H_0` let `Q_g(y)` be the sum of `Q_w(y)` over the words `w` with `[w] = g`; by (a) `Q_g(y) <= 1`. Let `n` run through the multiples of `ℓ_0`, and put `k = n/ℓ` and `k_0 = n/ℓ_0`.

Fix a point `x` in `X`. For words `w_i` of length `k` in `A_i`, `i = 1, ..., m`, and `g` in the ball `B_n` of `H_0` let

    y  =  y(w_1, ..., w_m, g)  =  [w_1] ... [w_m] g x,        R(y) = P^1_(w_1)(y) ··· P^m_(w_m)(y) · Q_g(y).

The order of the factors in `y` does not matter, as the groups commute.

**Below.** Fix `i`, and also `g` and all words except `w_i`. Then `y = [w_i] x_0` with a point `x_0` that does not depend on `w_i`. By Lemma 1, for all but `2^-k |A_i|^k` of the words `w_i`

    P^i_(w_i)(y)  >=  e^(-τ_i n),        τ_i = (1/ℓ) log(4M_i) + (σ/ℓ) log(2|A_i|).

So for each `g` this holds for all `i` at the same time, except for a share of at most `m 2^-k` of the `(w_1, ..., w_m)`. Now fix `w_1, ..., w_m`. By Lemma 2 the sum of `Q_g(y)` over `g` is at least `e^((v_0-ε)n)`, because `a(H_0,S_0) = v_0`. Let `τ` be the sum of the `τ_i`, and `W` the product of the numbers `|A_i|^k`. For large `n` the ball `B_n` of `H_0` has at most `e^((v_0+ε)n)` elements. So

    sum of R(y) over all (w_1, ..., w_m, g)  >=  e^(-τn) W ( e^((v_0-ε)n) - m 2^-k e^((v_0+ε)n) )  >=  (1/2) e^(-τn) W e^((v_0-ε)n)

for large `n`, since `2ε < (log 2)/ℓ`.

**Above.** Let `y_1, ..., y_s`, `s = s(n,δ)`, be a largest set of points of which any two are moved to a distance of at least `δ` by some product of at most `n` elements of `S`. So for each `y` there is a `j` with `d(gy, gy_j) < δ` for all such products `g`. The weights in `R(y)` are values at points `gy`, where `g` lies in one of the groups and has length at most `n` there. By (c) `R(y) <= e^(nω(δ)) R(y_j)`, where `R(y_j)` is formed with the same words and the same `g`, and `ω(δ)`, now the sum of the numbers in (c) for the weights of all the groups, tends to 0 for `δ -> 0`. For a fixed `y_j` the sum of `R(y_j)` over all `(w_1, ..., w_m, g)` is at most 1, by (a) for each factor. So the sum of all `R(y)` is at most `e^(nω(δ)) s(n,δ)`.

**Together.** `s(n,δ) >= (1/2) e^(-(τ+ω(δ))n) W e^((v_0-ε)n)`. Let `n -> ∞`, then `δ -> 0`:

    h(S,X)  >=  v_0 - ε - τ + sum over i >= 1 of (1/ℓ) log |A_i|.

Here `(1/ℓ) log|A_i| >= v_i - (log 2)/ℓ`, and `(1/ℓ) log(2|A_i|) <= v_i + (log 2C)/ℓ`. Let `ℓ -> ∞`; then `ε -> 0`, and `(1/ℓ) log(4M_i) -> 0`, since `M_i` depends on `σ` only. This gives `h(S,X) >= v_0 + (1-σ)(v_1 + ... + v_m)`. As `σ` was arbitrary, the theorem follows. ∎

If there is no `H_0`, take the trivial group.

## 5. What the theorem gives

*1. Products of boundaries.* The action of a hyperbolic group on its Gromov boundary is amenable (S. Adams; E. Germain), and the entropy there is at most the growth rate, with the short proof on the page `amenable-actions-have-entropy-at-least-the-growth-rate`. Let `X` be the product of the boundaries of `H_1, ..., H_m` with the largest of the distances. A product of at most `n` elements of `S` is an `m`-tuple of elements of length at most `n`. So if finite sets `E_i` in the factors are such that each point of the factor stays closer than `δ/2` to a point of `E_i` under all elements of length at most `n`, then the product of the `E_i` has the same property for `X`, and `s(n,δ)` is at most the product of the `|E_i|`. For `E_i` one can take a largest set as in the definition of the entropy, for `δ/2`. So `h(S,X) <= v_1 + ... + v_m`. The product of amenable actions is an amenable action of the product. An amenable action of the product is amenable for each factor `H_i` alone: write the product as a union of cosets `H_i t`, and push the weights forward along `ht -> h`. So the other inequality is the theorem.

*2. `F_2 x F_2`.* The growth rate of a free group of rank 2 is `log 3`. The ball of radius `n` in the product has at most `(n+1)^2 · 16 · 3^n` elements. So `a(G,S) <= v(G,S) <= log 3`, and the least entropy is `2 log 3`.

*3. Left and right.* Let `H` be hyperbolic and not elementary. It is exact. So the left action of `H` on the Stone-Čech compactification `βH` is amenable, and by inversion the right action too. Two sequences of continuous maps from `βH` to the probabilities on `H` show this. There is a countable set of bounded functions on `H`, invariant under left and right translation, that contains the functions `x -> P_x(g)` for all these maps and all `g`, the point masses and the constant 1. The closed algebra that it generates belongs to a compact metric space `X` with commuting actions, both amenable, that contains `H` as an open orbit. The stabilizer of the point 1 in `H x H` is the group of all `(g,g)`. It is not amenable, so the action of `H x H` is not amenable either. ∎

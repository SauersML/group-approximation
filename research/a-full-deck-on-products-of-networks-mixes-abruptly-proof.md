---
rg: 2
id: a-full-deck-on-products-of-networks-mixes-abruptly-proof
kind: route
title: "One card spreads early on a product of small networks; sums over sets of cards, the octopus inequality and Golden-Thompson then bound the return probability of the deck, with explicit constants and without representation theory"
target: a-full-deck-on-products-of-networks-mixes-abruptly
requires: []
---

**Two facts from outside** are used: the octopus inequality of Caputo, Liggett and Richthammer (section 1), and the Golden-Thompson inequality `Tr e^(A+B) <= Tr e^A e^B` for real symmetric matrices (section 5). Everything else is proved here.

## 0. Notation

`W_1, ..., W_n` are finite sets, `2 <= |W_i| <= ℓ`, with symmetric rates `w_i >= 0` that make each `W_i` connected. `V = W_1 x ... x W_n`, `N = |V| >= 2^n`. Two places that differ exactly in the coordinate `i` have the rate `w_i(x_i, y_i)`; all other rates `w(x,y)` are 0. `Δf(x) = sum_y w(x,y)(f(x) - f(y))` and `H_t = e^(-tΔ)`, the heat kernel of one card. `Δ` is the sum of the Laplacians of the factors, so `H_t(x,y)` is the product of the heat kernels of the factors, and the eigenvalues of `Δ` are the sums of one eigenvalue for each factor. `g` is the smallest nonzero eigenvalue of a factor; so every nonzero eigenvalue of `Δ` is at least `g`. Put `t* = (log N)/(2g)`.

A deck is a bijection `σ` from places to cards; `σ(x)` is the card at `x`, and `p_c = σ^(-1)(c)` the place of the card `c`. For any symmetric rates `w >= 0` on a finite set of places

    L_w f(σ) = sum over pairs {x,y} of w(x,y) (f(σ) - f(σ τ_xy)),        D_xy(f) = <f, f - f(· τ_xy)> = (1/2) sum_σ (f(σ) - f(σ τ_xy))² >= 0,

so `<f, L_w f> = sum over pairs of w(x,y) D_xy(f)`. The law of the deck at time `T` is `e^(-T L_w)`. Renaming the cards commutes with `L_w`, so all diagonal entries are equal, the distances below do not depend on the start, and

    Z_w(T) := Tr e^(-2T L_w) = N! · P(the deck is back at time 2T) = 1 + (squared chi-squared distance from uniform at time T).

The total variation distance at time `T` is at most `(1/2)(Z_w(T) - 1)^(1/2)`.

## 1. The heat kernel comparison: `L_(H_t) <= t L_w`

This is Proposition 3 of Hermon, Kozma and Salez, for all symmetric rates `w >= 0`. It follows from the

**Octopus inequality** (Caputo, Liggett, Richthammer 2010, Theorem 2.3). For a place `k`, numbers `c_x >= 0` for `x != k`, and every `f`:
`sum over pairs {x,y} not containing k of c_x c_y D_xy(f)  <=  (sum_x c_x) · sum_x c_x D_kx(f)`.

*Proof of the comparison.* Let `P` be symmetric with entries `>= 0` and row sums 1. Fix `k`, put `D_xx = 0` and `S_k = sum_x P(k,x) D_kx`. In `sum_(x,y) P(k,x) P(k,y) D_xy` (ordered pairs) the terms with `x = k` or `y = k` give `2 P(k,k) S_k`; the others give at most `2 (1 - P(k,k)) S_k` by the octopus inequality with `c_x = P(k,x)`. The total is at most `2 S_k`. Sum over `k`: `L_(P²) <= 2 L_P`. With `P = H_(t/2^m), H_(t/2^(m-1)), ...` this gives `L_(H_t) <= 2^m L_(H_(t/2^m))`. As `m -> infinity`, `2^m H_(t/2^m)(x,y) -> t w(x,y)` for `x != y`. ∎

## 2. One card

**(2a)** On a factor with `m_i` places `|H_t(a,b) - 1/m_i| <= e^(-tg)`: expand in an orthonormal eigenbasis and use Cauchy-Schwarz. Put

    t_0 = log(2nℓ)/g.

On a product of at most `n` of the factors, with `M` places in all, every entry of `H_(t_0)` is at least `prod (1/m_i)(1 - m_i/(2nℓ)) >= (1/M)(1 - 1/(2n))^n >= 1/(2M)`.

**(2b)** `Tr H_t <= (1 + ℓ e^(-tg))^n <= exp(nℓ e^(-tg))`. At `t = log(nℓ)/g` this is `e`. So `sum over the eigenvalues μ != 0 of Δ of e^(-tμ) <= e - 1 < 2` there, and `Δ` has at most `2 (nℓ)^4` nonzero eigenvalues below `4g`, counted with multiplicity.

**(2c)** *If `tg >= log(2ℓ)`, then `|H_t f|_4 <= |f|_2` for the uniform probability on `V`.* By Minkowski's inequality this passes to products, so take one factor with `m <= ℓ` places. Let `f = c + φ` with `φ` of mean 0, `v = |φ|_2²`, `ψ = H_t φ`. Then `ψ` has mean 0, and `ψ(x)² <= m e^(-2tg) v <= v/4` for every `x`, as in (2a). From `4cψ³ <= 2c²ψ² + 2ψ^4` we get `(c+ψ)^4 <= c^4 + 4c³ψ + 8c²ψ² + 3ψ^4`. The mean is at most `c^4 + 2c²v + (3/16)v² <= (c² + v)² = |f|_2^4`.

**(2d) Small sets.** Let `u > 0`, `0 < η < 1`, let `p >= 1` be an integer with `pu >= log(2ℓ)`, and `κ = η^(4p)`. *If `|B| <= κN`, then `sum_(x,y in B) H_(u/g)(x,y) <= η |B|`.* Put `R(t) = <1_B, H_t 1_B>/|B| = sum_j a_j e^(-tμ_j)` with `a_j >= 0`, `sum a_j = 1`. By Jensen `R(u/g)^p <= R(pu/g)`. By Hölder and (2c), with `β = |B|/N`, `β R(pu/g) <= |1_B|_(4/3) |H 1_B|_4 <= β^(3/4) β^(1/2)`. So `R(u/g) <= β^(1/(4p)) <= η`.

## 3. Functions of the deck, sorted by sets of cards

This section is about any connected network with `N` places. For a set `S` of cards let `F_S` be the space of functions of `σ` that depend only on the places of the cards in `S`, and

    V_S = { f in F_S : f is orthogonal to F_(S - s) for every s in S },      High_K = { f : f is orthogonal to F_S for every S with |S| <= K }.

All of these are invariant under `L_w`, for all rates: for `F_S` this is clear, and `L_w` is symmetric. By induction on `|S|`, `F_S` is the sum of the `V_T` with `T ⊆ S`. So the sum of all `V_S` with `|S| <= K` and of `High_K` is the whole space.

**(3a)** *If invariant subspaces `U_1, U_2, ...` of a symmetric `L` together span the space, then `Tr e^(-2TL) <= sum_j Tr_(U_j) e^(-2TL)`.* The projection to an eigenspace `E_λ` maps `U_j` into `U_j ∩ E_λ`, so `E_λ` is the sum of the `U_j ∩ E_λ`. Hence

    Z_w(T)  <=  sum over |S| <= K of Tr_(V_S) e^(-2T L_w)  +  Tr_(High_K) e^(-2T L_w).                    (1)

**(3b)** *Let `f in V_S` and `s in S`. If the places of the other cards of `S` are fixed, the sum of `f` over the `N - |S| + 1` free places for `s` is 0.* This sum, divided by `N - |S| + 1`, is the conditional expectation of `f` given the places of `S - s`, that is, the projection of `f` to `F_(S-s)`.

**(3c) The complete graph.** Let `J_N = sum over all pairs of (1 - τ_xy)`. The sum over all pairs of places is also the sum over all pairs of cards: with `f^(cd)(σ) = f(τ_cd σ)`, `J_N f = sum over pairs {c,d} of cards of (f - f^(cd))`.

*On `V_S`, `|S| = k`: `J_N >= k(N - k + 1)`.* Every pair contributes `<f, f - f^(cd)> >= 0`. Keep only the pairs with `s in S`, `d not in S`. For fixed `s`, (3b) gives `sum_(d not in S) (f - f^(sd)) = (N - k + 1) f`; the term `d = s`, which is 0, may be added.

*On `High_K`: `J_N >= (N/2) min(K+1, N/2)`.* Induction on `N`. Let `h = ⌊N/2⌋`.

* *First, `J_N >= N²/4` on `High_h`.* For `N <= 2` this space is 0, because the places of `N - 1` cards determine the deck. Let `N >= 3`. For a place `v` and a card `c` let `f_(v,c)` be `f` on the decks with `c` at `v`, a function of the deck of the other `N - 1` cards on the other `N - 1` places. If a function of that smaller deck depends on at most `h - 1` cards, its extension by 0 depends on at most `h` cards, the additional one being `c`. So `f_(v,c)` lies in `High_(h-1)` of the smaller deck. Every pair of places avoids `N - 2` places `v`. By the whole claim for `N - 1` places and `K = h - 1`, since `h >= (N-1)/2`,

      (N-2) <f, J_N f> = sum_(v,c) <f_(v,c), J_(N-1) f_(v,c)>  >=  sum_v ((N-1)/2)² |f|²  =  N ((N-1)²/4) |f|²  >=  N · (N(N-2)/4) |f|².

* *Now `High_K`.* It is enough to look at an eigenvector `f` of `J_N` in `High_K`, with eigenvalue `μ`. If `f` lies in `High_h`, use the first part. If not, `f` is not orthogonal to some `V_T` with `|T| <= h`, and `|T| >= K + 1` because `f` is in `High_K`. The projection of `f` to the invariant space `V_T` is an eigenvector with the same `μ`. So `μ >= |T|(N - |T| + 1) >= |T| N/2 >= (K+1) N/2`.

**(3d)** *Suppose all entries of `H_t` are at least `1/(2N)`. Then `L_w >= k/(4t)` on `V_S` for `|S| = k <= N/2`, and `L_w >= min(K+1, N/2)/(4t)` on `High_K`.* By section 1, `J_N/(2N) <= L_(H_t) <= t L_w`; now use (3c).

## 4. Small products mix early

*Let `U` be a product of at most `n` of the factors, with `M` places. If `T >= 4 t_0 log M`, then `Z_U(T) <= 4`.* By (2a) we may use (3d) with `t = t_0`. Take `K = ⌊M/2⌋` in (1). Since `dim V_S <= M^k` for `|S| = k`, `V_S` contributes at most `M^k e^(-2Tk/(4t_0)) <= M^k M^(-2k) = M^(-k)`, and the sum over all `S` is at most `(1 + 1/M)^M <= e`. The space `High_K` has at most `M! <= M^M` dimensions, and each contributes at most `e^(-2TM/(8t_0)) <= M^(-M)`; together at most 1.

## 5. Rows and columns: `log Z(t*) <= 4mN`, with `m = ⌊√n⌋ + 1`

*For any two networks with `M'` and `M''` places and their product, with `N = M'M''` places,*

    Z(T) <= N! (Z'(T)/M'!)^(M'') (Z''(T)/M''!)^(M'),      so      log Z(T)/N  <=  2 + log Z'(T)/M' + log Z''(T)/M''.          (2)

*Proof.* Write the places as a table. `L = L_row + L_col`, where `L_row` has the pairs in a common row (a copy of the first network) and `L_col` those in a common column. By Golden-Thompson `Z(T) <= Tr e^(-2T L_row) e^(-2T L_col)`. The first factor connects `σ` only with `σπ` where `π` keeps every card in its row, the second only with `σπ` where `π` keeps every card in its column. A permutation with both properties is the identity. So a diagonal entry of the product is the product of the diagonal entries, and all diagonal entries are equal. The `M''` rows are independent decks, hence the diagonal entry of the first factor is `(Z'(T)/M'!)^(M'')`; the same for the columns. The second form follows from `log N! <= N log N` and `log M! >= M log M - M`. ∎

Divide the `n <= m²` factors into at most `m` groups of at most `m` factors. A group has at most `ℓ^m` places. If

    8 m (log ℓ) log(2nℓ) <= n log 2,                                                        (A)

then `4 t_0 m log ℓ <= (n log 2)/(2g) <= t*`, so by section 4 `Z(t*) <= 4` for each group, and `log 4 < 2`. Putting the groups together one after the other, (2) gives `log Z(t*)/N <= 2m + 2(m-1) <= 4m`.

## 6. The choice of the constants

Let `0 < δ < 1` and `T = (1+δ) t*`. Put

    u = δ/8,   r = u/g,   η = δ²/128,   p = ⌈log(2ℓ)/u⌉,   κ = η^(4p) <= 1/2,   K = ⌊κN⌋.

`κ` depends only on `δ` and `ℓ`. The two parts of (1) with this `K` are treated in sections 7 and 8.

## 7. High layers

By (3d) with `t = t_0`, `L >= κN/(4t_0)` on `High_K`, because `K + 1 >= κN` and `N/2 >= κN`. Since `2T = 2t* + 2δt*`,

    Tr_(High_K) e^(-2TL)  <=  exp(-2δt* κN/(4t_0)) Z(t*)  <=  exp( 4mN - δκN (log N)/(4 log(2nℓ)) ).

As `log N >= n log 2` and `N >= n`, this is at most `e^(-n)` as soon as

    4 (4m+1) log(2nℓ) <= δκ n log 2.                                                        (B)

(A) and (B) hold for all `n >= n_0(ℓ, δ)`, because `m <= √n + 1`.

## 8. Low layers

Let `|S| = k <= κN` and `Q = H_r`. On functions of `x = (x_s)_(s in S)` in `V^S` let `L_ind = sum_(s in S) (1 - Q)_s`, where `(1-Q)_s` acts on the coordinate `s`: `k` independent cards. For `f in F_S` let `f̂(x)` be `((N-k)!)^(1/2)` times the value of `f` when the cards `s` lie at the places `x_s`, if these are different, and 0 otherwise. A vector of `k` different places belongs to `(N-k)!` decks, so `|f̂| = |f|`, and scalar products are kept too.

**(8a) Comparison with independent cards.** `<f̂, L_ind f̂> <= <f, L_Q f> + ηk |f|²` *for `f in F_S`.* Write the sum over `x` as a sum over decks, and the new place of the card `s` as the place `p_d` of a card `d`:

    <f̂, L_ind f̂>  =  sum_σ f(σ) sum_(s in S) sum_d Q(p_s, p_d) ( f(σ) - [d not in S - s] f(τ_sd σ) ).

The term `d = s` is 0. For cards `c != d` put `A(c,d) = sum_σ Q(p_c,p_d) f(σ)(f(σ) - f(τ_cd σ))`. The exchange of the cards `c` and `d` exchanges `p_c` and `p_d`, and `Q` is symmetric, so `A(c,d) = (1/2) sum_σ Q(p_c,p_d)(f(σ) - f(τ_cd σ))² >= 0`. Hence the terms with `d not in S` are `sum_(s in S, d not in S) A(s,d) <= sum over all pairs {c,d} of A(c,d) = <f, L_Q f>`. The terms with `d in S - s` are `sum_σ f(σ)² sum_(s != d in S) Q(p_s,p_d)`, at most `ηk |f|²` by (2d) for the set `B` of the places of the cards in `S`.

**(8b) The trace on `V_S`.** Let `f_1, f_2, ...` be an orthonormal basis of `V_S` with `L f_j = λ_j f_j`. By section 1 and (8a), `r λ_j >= <f_j, L_Q f_j> >= <f̂_j, L_ind f̂_j> - ηk`. With `a = 2T/r`:

    e^(-2Tλ_j)  <=  e^(aηk) exp(-a <f̂_j, L_ind f̂_j>).

Let `φ_i` be an orthonormal eigenbasis of `Δ`, with eigenvalues `μ_i`. By (3b) the sum of `f̂_j` over any single coordinate is 0. So `f̂_j` lies in the span of the products `φ_ω = prod_s φ_(ω_s)(x_s)` with all `μ_(ω_s) != 0`, and `L_ind φ_ω = (sum_s (1 - e^(-r μ_(ω_s)))) φ_ω`. The numbers `<f̂_j, φ_ω>²` have the sum 1 over `ω`, and at most 1 over `j`. Since `exp` is convex, summation over `j` gives

    sum_j exp(-a <f̂_j, L_ind f̂_j>)  <=  sum_ω exp(-a sum_s (1 - e^(-r μ_(ω_s))))  =  Φ^k,      Φ = sum over μ_i != 0 of exp(-a(1 - e^(-r μ_i))).

So `Tr_(V_S) e^(-2TL) <= b^k` with `b = e^(aη) Φ`, also for `k = 0`. The sum over all `S` with `|S| <= K` is at most `(1+b)^N <= e^(Nb)`.

**(8c) `Nb` is small.** Here `a = (1+δ)(log N)/u`, so `aη = (1+δ)(δ/16) log N <= (δ/8) log N`. We use `1 - e^(-x) >= x - x²/2`.

* `μ_i >= 4g`: `a(1 - e^(-4u)) >= (1+δ)(4 - 8u) log N = (1+δ)(4 - δ) log N >= 3 log N`. There are at most `N` such eigenvalues; together they give at most `N^(-2)`.
* `g <= μ_i < 4g`: `a(1 - e^(-u)) >= (1+δ)(1 - δ/16) log N >= (1 + δ/2) log N`. By (2b) there are at most `2(nℓ)^4` of them.

So `Nb <= N^(δ/8) ( 2(nℓ)^4 N^(-δ/2) + N^(-1) ) <= 3(nℓ)^4 N^(-3δ/8)`.

**The upper bound.** From (1), sections 7 and 8, for `n >= n_0(ℓ, δ)`:

    1  <=  Z((1+δ)t*)  <=  exp( 3(nℓ)^4 2^(-3δn/8) ) + e^(-n)  ->  1.   ∎

## 9. The lower bound

Let `W_i` be a factor with the eigenvalue `g`, `φ` an eigenfunction for it with `max |φ| = 1`, and `h(x) = φ(x_i)`. Then `Δh = gh`, `|h| <= 1`; since `φ` has mean 0 and `sum |φ| >= 1`, the sum of the positive values of `φ` is at least `1/2`, and that of `h` at least `N/(2ℓ)`. Let `R` be the set of the cards that start at places with `h > 0`, and

    F(σ) = sum_(c in R) h(p_c),       D(σ) = sum_(c != d in R) h(p_c) h(p_d) = F² - sum_(c in R) h(p_c)².

*Mean.* `L F = gF`, so at time `t` the mean of `F` is `M = e^(-gt) F(start) >= e^(-gt) N/(2ℓ)`.

*Second moment.* `L D = 2gD + sum_(c != d in R) w(p_c,p_d)(h(p_c) - h(p_d))² >= 2gD`: for the product `h(p_c) h(p_d)` add the moves of the single cards; the exchange of `c` and `d` changes nothing, but the two sums count it with `-w(p_c,p_d)(h(p_c)-h(p_d))²`, which must be taken out. So `(d/dt) E D <= -2g E D`, and at time `t` `E D <= e^(-2gt) D(start) <= M²`. Hence `E F² <= M² + N`: the variance is at most `N`. For a uniformly random deck `E L D = 0`, so `E D <= 0` and `E F² <= N`.

*Distance.* By Chebyshev `P(F <= M/2) <= 4N/M²` at time `t`, and `P(F > M/2) <= 4N/M²` for a random deck. So the total variation distance is at least `1 - 8N/M²`. At `t = (1-δ)t*` we have `M² >= N^(1+δ)/(4ℓ²)`, and the distance is at least

    1 - 32 ℓ² N^(-δ)  >=  1 - 32 ℓ² 2^(-δn)  ->  1.   ∎

## Remark: slowly growing factors

The constants are explicit, so `ℓ` need not be fixed. The proof only needs (A), (B) and `(nℓ)^4 2^(-3δn/8) -> 0`, `ℓ² 2^(-δn) -> 0`. Since `κ` is a power of `1/ℓ` up to constants, with an exponent that depends only on `δ`, all of them hold for every fixed `δ` if `log ℓ / log n -> 0`. For `ℓ` as large as a power of `n`, (B) fails for small `δ`.

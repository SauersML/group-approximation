---
rg: 2
id: explicit-forcing-constant-for-one-hidden-word-proof
kind: route
title: Count how often each relation is used in the short proof
target: explicit-forcing-constant-for-one-hidden-word
requires:
  - lamp-rooms-group-has-no-matrix-imitation
artifacts:
  - research/artifacts/shadow/forcing_constant_check.py
---

The proof is that of `notes/short-proof/lamps.tex` (as it stood in commit `78e3865458`), for a variant of its group, with a number in the place of every `o(1)`. From that text we use only the following, which hold for matrices of every size without any error term: the properties (a), (b), (c), (d) of the score; Proposition "a hidden sign is noticed"; Lemma "the winner"; and the energy estimate for the added matrix `y_0` in Detail H. The smoothing lemma is proved again below, in a form that uses few relations.

**Constants.** `|S| <= 36`, `l = 7`, `n = 2^37`, `K = 305`, `q = 36 n K^2 < 4.7 * 10^17`, `α = 10^-25`, `η = 10^-6`, `ε = 8 * 10^-60`, `R = 1300`. The main inequalities between them were checked in exact arithmetic by the artifact, and all of them again by the reader.

## 1. The relations

**Copies of copies.** `(b_Q)_P = μ^-1 b_(P*Q) μ` with `P*Q = {p*q}`. Here `{0}*{0} = {0}`, `{0}*N = E` (the even numbers), `{0}*E = 4N`, `N*{0} = {2^i-1}`, `N*N = N`, `N*E = {2^i(4k+1)-1}`. So for `r` in `S_0`, with words in the letters of `S`:

| `s` | word for `s_0` | word for `s_∞` |
|---|---|---|
| `r` | `r_0` | `r_∞` |
| `r_0` | `μ^-1 r_0 μ` | `μ^-1 π_2 r_E π_2 μ` |
| `r_E` | `μ^-1 π_1 r_E π_1^-1 μ` | `μ^-1 π_3 r_E π_3 μ` |
| `r_∞` | `μ^-1 r_E μ` | `μ^-1 r_∞ μ` |

As `μ` and `π_1` are products of two letters, `s_0` has at most 9 letters and `s_∞` at most `l = 7`.

**Rooms.** Room `j`, for `0 <= j < n`, is the set of all positions `a(2j)t`. There is a word `g_j` of at most `4 * 37 = 148` letters of `S` that permutes the first numbers and carries `0` to `2j`: read the 37 binary digits of `j` from the left, for each digit apply `π_1`, which carries `2i` to `2(2i)`, and then `T`, which carries `2i` to `2i+2`, if the digit is 1. Put

    s_[j] = g_j s_0 g_j^-1,      p_j = g_j p g_j^-1.

`s_[j]` does in room `j` what `s` does in the half `a`. It has at most `K = 305` letters, all in `S`. `p_j` is the exchange `dt <-> a(2j)t` and has at most 297 letters. We write `s_*` for the word for `s_∞`.

All these words are conjugates of one letter by a word. So if the matrices of the letters are exact involutions, those of `s_[j]`, `s_*` and `p_j` are, too.

**The list.** For `s, b` in `S` and rooms `i != j`:

- R1: `s_[i] b_[j] = b_[j] s_[i]` (length at most 1220);
- R2: `s_* s_[i]` commutes with `b_[i]` (1234), because `s_* s_[i]` does nothing in room `i`;
- R3: `s_* s_[i] = s_[i] s_*` (624);
- R4: `p_j s_[i] = s_[i] p_j` (1204), because `p_j` fixes all positions in room `i`;
- R5: `p_i σsσ p_i = s_[i]` (902), because `ait -> dt -> at -> ...` and back;
- R6: `sx = xs`; the square of each letter; and `(ct)^2 = 1` for each letter `t` (18), `c^2 = 1`.

All have length at most `R`.

## 2. Reduction to matrices with `c = -1`

Let `e` be the error in the theorem, let `C = 10^64`, and suppose `|c - 1| > C e` for the given matrices, which we write with a hat. (For `e = 0` the same argument works with all errors equal to 0.)

`ĉ` is unitary and `|ĉ^2 - 1| <= e`. Replacing each eigenvalue by the nearer of `1, -1` gives `1 - 2Q` with a projection `Q` and `|ĉ - (1-2Q)| <= e`. So `2 sqrt(τ(Q)) = |2Q| > (C-1)e`. From `(ct)^2 = t^2 = c^2 = 1` we get `|ĉ t̂ - t̂ ĉ| <= 3e`, so `|Q t̂ - t̂ Q| <= 2.5e`.

On the range of `Q` consider `u = Q t̂ Q`. Then `|u - t̂Q| <= 2.5e` and `|Q - u*u| = |((1-Q)t̂Q)*((1-Q)t̂Q)| <= 2.5e`. Replacing the singular values of `u` by 1 gives a unitary matrix `v` on the range of `Q` with `|v - t̂Q| <= 5e`. Then `|v^2 - Q| <= 10e + e`, and rounding eigenvalues gives an exact involution `t'` with `|t' - t̂Q| <= 16e`. Changing one letter at a time, a word of `m` letters has `|w' - ŵQ| <= 16 m e`. So the relations of length at most `R` hold for the `t'` up to `(16R+1)e <= 17Re`, and `|c' + Q| <= 17Re`, too.

These are lengths in the large space. In the normalization of the range of `Q` they are divided by `sqrt(τ(Q))`, so they are at most `34R/(C-1) <= ε`.

*From now on* the letters are exact unitary involutions, every relation in the list holds up to `ε`, and `|ĉ + 1| <= ε`. We drop the hats. We derive a contradiction. Put `w = σzσ`. As `c = wxwx`, `|wx + xw| <= ε`.

## 3. Lists

Lists, bounded, full and symmetric lists, mixtures and the score `m_X(D)` are as in `lamps.tex`. A word `g` acts on a list by `gX = (g x_i g^-1)`. *One use of a relation costs `2ε`:* if `g = g'` is a relation of the list, then `|hgkX - hg'kX| <= 2ε` for all words `h, k` and all bounded lists `X`, however long.

`E(X)^2 = Σ_(s in S) |sX - X|^2` and `E_i(X)^2 = Σ_(s in S) |s_[i] X - X|^2`. A word `g` of `m` letters of `S` satisfies `|gX - X| <= m E(X)` exactly. In particular `|s_[i]X - X| <= K E(X)` and `|s_*X - X| <= l E(X)`.

**Smoothing lemma.** For every room `i` there is an average `R_i` of words in `S` such that for all bounded `X`, with `E = E(X)`,

    (3.1)   ( Σ_i E_i(R_i X)^2 )^(1/2)  <=  6 ( (l+1) E + 3 q n^(3/2) ε ),
    (3.2)   |R_i X - X|  <=  sqrt(5qn) K E.

*Definition.* Fix `s` and `i`. For rooms `k` let `Q_k = (1 + s_[k])/2`, acting on lists. It is an exact orthogonal projection. Let `F = (1 + s_* s_[i])/2`, let `U` be the product of the `Q_k`, `k != i`, where smaller `k` act first, let `B = UF` and `P^s = B*B`. So `P^s` is an average of words, it is self-adjoint, and `0 <= P^s <= 1`, all exactly. Let `M` be the average of the `P^s` over `s in S`, and `R_i = (1 + M + ... + M^(q-1))/q`.

*Proof of (3.1).* (i) `R_i` keeps almost only what all `P^s` keep. As `1 - P^s <= |S|(1-M)` and `R_i(1-M) = (1-M^q)/q`, we have `R_i(1-P^s)R_i <= |S|/q`, so the operator `R_i(1-P^s)` has norm at most `sqrt(|S|/q) <= 1/(K sqrt(n))`. Hence

    |R_i (1-s_[i]) X|  <=  |P^s (1-s_[i]) X| + E/sqrt(n)  <=  |B (1-s_[i]) X| + E/sqrt(n).

(ii) *`n` copies cost no more than one move.* Let `A = (1-s_*)X`, so `|A| <= lE`. Let `v_0 = A`, `v_k = Q_k v_(k-1)`, where `k` runs through the rooms in increasing order, and `f_k = (1-Q_k)v_(k-1)`. By Pythagoras `Σ|f_k|^2 <= |A|^2`, exactly. Now

    F(1-s_[i])X = (1 - s_[i] + s_*s_[i] - s_*)X / 2,      (1-s_[i])A/2 = (1 - s_[i] - s_* + s_[i]s_*)X / 2,

and by R3 they differ by at most `ε`. So `B(1-s_[i])X` is within `ε` of `U(1-s_[i])A/2`. We move `(1-s_[i])/2` to the left past all `Q_k` with `k < i`. Each such step uses R1 on the two bounded lists that make up `A`, with weight 1/4, and costs at most `ε`. The result is `f_i` with some more projections applied. So `|B(1-s_[i])X| <= |f_i| + nε`, and

    ( Σ_i |B(1-s_[i])X|^2 )^(1/2)  <=  lE + n^(3/2) ε.

(iii) `s_[i]` commutes with every factor of `R_i`: with `s'_[k]`, `k != i`, by R1, and with `s'_* s'_[i]` and its inverse by R2. There are at most `2n(q-1)` factors, each with weight 1/2. So `|(1-s_[i])R_iX - R_i(1-s_[i])X| <= 2nqε`.

Together, `(Σ_i |s_[i]R_iX - R_iX|^2)^(1/2) <= lE + n^(3/2)ε + E + 2 q n^(3/2) ε`. Adding up the squares over at most 36 elements `s` gives (3.1).

*Proof of (3.2).* As `0 <= R_i <= 1`, `|X - R_iX|^2 <= <X,(1-R_i)X>`, and this is at most the largest `<X,(1-M^k)X>` with `k < q`, so at most `q <X,(1-M)X>`. So we need `<X,(1-P^s)X> = |X|^2 - |BX|^2 <= 5nK^2E^2`.
First, `|X|^2 - |FX|^2 = |X - s_*s_[i]X|^2/4 <= (l+K)^2E^2/4 <= K^2E^2`. Next let `X' = FX`. With `V = s_*s_[i]X`, `|s_[k]V - V| <= KE + 2(l+K)E`, so `|(1-Q_k)X'| <= (KE + (l+K)E)/2 <= 1.02 KE`. Let `v_0 = X'`, and let `v_k` be the lists that arise when the factors `Q_k` of `U` are applied one after another. The number `D = 2 Re <X', X' - UX'>` is at least `|X'|^2 - |UX'|^2 = Σ|(1-Q_k)v|^2`, where `v` is the list before `Q_k`. And
`<X', X'-UX'> = Σ <(1-Q_k)X', (1-Q_k)v> <= sqrt(n) 1.02KE sqrt(D)`. So `sqrt(D) <= 2.04 sqrt(n) KE`, and `|X'|^2 - |UX'|^2 <= D <= 4.17 nK^2E^2`. QED

## 4. The game

Let `CC` be the set of full symmetric lists `X` with `E(X) <= α`. By the winner lemma there is `X` in `CC` with `m_X(σD) <= 1/2` for all `D` in `CC`. (Its proof uses only that `σ` is an exact involution, that `CC` is closed under mixtures and contains the list `(1)`, and that the matrices have finite size.)

**Good rooms.** By (3.1) there is a set `I` of `n/2` rooms with `E_i(R_iX) <= sqrt(2/n) * 6((l+1)α + 3qn^(3/2)ε)` for `i` in `I`. Let `Y` be the mixture of the lists `p_jX`, `j in I`, with equal probabilities, and let `H` be the mixture of `Y`, `YxY`, `YYY` with equal probabilities. These lists are full and symmetric.

**One room left out.** Fix `i` in `I`. Let `Y^i` be the mixture of the `p_jX`, `j in I`, `j != i`, and form `H^i` from it as `H` from `Y`. Then `|Y - Y^i|^2 <= 4/n`. In a product of bounded lists the errors of the factors add up, and `(1 + 4 + 9)/3 = 14/3 < 2.17^2`. So `|H - H^i| <= 2.17 sqrt(4/n)`.
Now replace `X` by `X_i = R_iX` in every factor of `H^i`, and call the result `Δ`. It is bounded and symmetric, because `R_i` acts member by member, commutes with `*` and with rotations. By (3.2), `|H^i - Δ| <= ξ := 2.17 sqrt(5qn) K α < 10^-7`.

**The view from room `i`.** Let `s in S`. By R5 and R4, `σsσ p_i p_j = p_i s_[i] p_j = p_i p_j s_[i]`, two uses. So `σsσ` moves the list `p_i p_j X_i` by at most `|s_[i]X_i - X_i| + 4ε`. By R5, and since `s_[i]` is a word of `K` letters of `S`, which commute with `x`, it moves the list `(p_i x p_i)` with one member by at most `(K+2)ε`. So it moves `p_iΔ` by at most `2.17 |s_[i]X_i - X_i| + (K+11)ε`.

*Making the list full.* Let `M = Σ yy* = Σ y*y <= 1` over `y in p_iΔ`, and `y_0 = sqrt(1-(1-η)M)`. The list `L = (sqrt(1-η) p_iΔ, y_0)` is full and symmetric, and by Detail H a unitary matrix that moves `p_iΔ` by `ν` moves `L` by at most `(1 + 1/sqrt(η))ν = 1001ν`. Let `D = σL`. Then

    E(D)  <=  1001 ( 2.17 E_i(X_i) + 6(K+11)ε )  <=  α.

So `D` is in `CC`. Moreover `|y_0|^2 = 1 - (1-η)|Δ|^2 <= η + 2ξ`, as `|Δ| >= 1 - ξ`. So, up to a zero added, `p_iH^i` is within `ξ + η + sqrt(η+2ξ)` of `σD = L`. By (a), (d) and the choice of `X`

    m_(p_iX)(H)  <=  m_X(p_iH^i) + 2 * 2.17 sqrt(4/n)  <=  1/2 + 2( 2.17 sqrt(4/n) + ξ + η + sqrt(η+2ξ) )  <  1/2 + 0.0022.

By (c), `m_Y(H)` is at most the average of these numbers over `i in I`. So `m_Y(H) < 1/2 + 0.0022`.

**The sign is noticed.** By R5 for `s = z`, `w p_i = p_i z_[i]`. So `w` moves `p_iX` by at most `Kα + 2ε`, and hence also `Y`. This is below `1/300`, and so is `|wx + xw| <= ε`. By the proposition `m_Y(H) >= 1/2 + 1/400`. This is a contradiction. QED

**Where the size comes from.** `1/ε` is about `10^5 n q / α`, and `1/α` is about `5 * 10^7 sqrt(qn) K`. With `q = 36 n K^2` this is a constant times `n^3 K^4`. The number `n` has to be about `10^11` because of the factor `1001`, the price of making a list full, and because of `|S|` and `l`.

---
rg: 2
id: chromatic-number-nearly-enough-in-two-families-proof
kind: route
title: "Hyperbolic groups: a ball of radius n/2 has diameter n, and colouring greedily outwards needs few more colours. Lamplighter groups: a random linear quotient keeps everything of length at most n, and a random painting of a quotient is corrected by the local lemma"
target: chromatic-number-nearly-enough-in-two-families
requires: []
---

Logarithms have base 2.

## 1. Theorem A

The ball `B(⌊n/2⌋)` has diameter at most `n`, so all its places have different colours, and `χ_n ≥ β(⌊n/2⌋)`. By Theorem 1 of [half-the-distance-suffices-in-hyperbolic-groups](half-the-distance-suffices-in-hyperbolic-groups.md) there is a painting `c` with `β(R_c(n)-1) < (1-ε)^{-1} log β(⌊n/2⌋)` for all large `n`. This proves the first part.

For the second part give colours to the places one after the other, in the order of their distance from 1. A place `w` must avoid the colours of the earlier places at distance at most `n`. So `χ_n ≤ N(n,0)`, where `N(n,0)` is the largest number of places `u` (with `w` itself) with `d(u,w) ≤ n` and `|u| ≤ |w|`. If one factor is not virtually cyclic, then by section 3 of the proof of that page `N(n,0)` is at most a polynomial in `n` times `β(⌊n/2⌋)`. Otherwise `G` has polynomial growth, and `χ_n ≤ β(n) ≤ C·β(⌊n/2⌋)`. ∎

## 2. Painting a quotient

**Proposition.** Let `0 < ε < 1`. There is a number `b_0`, which depends only on `ε`, such that the following holds for every finitely generated group `G`. Let `Q` be a quotient of `G` in which no element `g ≠ 1` with `|g| ≤ n` becomes trivial, and let `V` be the number of elements of `Q` of length at most `n`, for the images of the generators. Let `2R ≤ n`, `b = β(R) ≥ b_0` and `V ≤ 2^{(1-ε)b}`. Then `G` has a painting in which any two different places at distance at most `n` have different views of radius `R`.

*Proof.* The map `G → Q` is injective on `B(R)`, because `2R ≤ n`. Paint `Q` with independent fair coins. For two different places `w, u ∈ Q` at distance at most `n` let `A(w,u)` be the event that they have the same view, that is, `c(wt) = c(ut)` for all `t` in the image of `B(R)`. If their distance is more than `2R`, then all `2b` places are different, and `P(A) = 2^{-b}`; we call the event *far*. If their distance is at most `2R`, the event is *near*, and `P(A) ≤ 2^{-b/2}` by the Lemma in the proof of [two-colours-tell-all-places-apart](two-colours-tell-all-places-apart.md), applied to `Q`.

An event depends on at most `2b` places. Each place occurs in the events of at most `2b` places in one of the two roles, and then there are at most `β(2R) ≤ b²` partners for near events and at most `V` for far ones. So each event has a place in common with at most `4b⁴` near and `4b²V` far events. Take the weights `x_1 = 1/b⁵` for near and `x_2 = 1/(b³V)` for far events. The sum of the weights of the neighbours is at most `8/b`, so the product of the numbers `1 - x_i` over the neighbours is at least `½` for large `b`. The conditions of the local lemma are `2^{-b/2} ≤ 1/(2b⁵)` and `2^{-b} ≤ 1/(2b³V)`; both hold for large `b`. So finitely many events can be avoided together, and by compactness all of them. Now give each place of `G` the colour of its image in `Q`. If `g, g' ∈ G` are different and have distance at most `n`, then their images are different and have distance at most `n`. So their views are different. ∎

## 3. A linear quotient of the lamplighter group

Let `G = (F_q)^M ≀ Z` as in Theorem B. We write its elements as `(f,z)`, where `z ∈ Z` is the position and `f = (f_1,...,f_M)` is a vector of Laurent polynomials over `F_q`: the coefficient of `X^i` in `f_j` is the setting of the lamp `j` at the place `i`. A step to the right acts as multiplication by `X`. Let `wt(f)` be the number of coefficients of `f` that are not 0. If `f ≠ 0` and `r` is the number of places of the smallest interval that contains all lamps that are on, then

(1)   `|(f,0)| ≥ 2(r-1) + wt(f)`,

because a closed way that visits both ends of the interval has at least `2(r-1)` steps.

Let `x` be as in Theorem B; it exists and is unique, since the left side of its equation increases from 0 to `q^M > 1`. Let `V_r` be the number of all `f` with lamps on only at the places `0,...,r-1` and with `wt(f) ≤ n - 2(r-1)`. Since `x < 1`,

(2)   `V_r ≤ Σ_f x^{wt(f) - n + 2r - 2} = x^{-(n+2)}·x^{2r}(1+(q-1)x)^{Mr} = x^{-(n+2)}`,

where the sum is over all `f` with lamps on only at `0,...,r-1`.

**Lemma.** For every `n ≥ 1` there are a number `m` with `m·s ≤ n·log(1/x) + O(log n)` and a homomorphism from `G` to a group `W ⋊ Z` with `|W| = q^m` that is trivial on no element `g ≠ 1` with `|g| ≤ n`.

*Proof.* Let `m` be the smallest number with `q^m > 1 + Σ_r r·V_r`, where `1 ≤ r ≤ n/2 + 1`. By (2) the sum is at most `(n+2)²x^{-(n+2)}`, which gives the bound for `m`. Let `W` be the field with `q^m` elements. Choose `θ ∈ W`, `θ ≠ 0`, and `b_1,...,b_M ∈ W` at random, and let `ρ(f) = Σ_j b_j f_j(θ)`. This is linear over `F_q`, and `ρ(Xf) = θρ(f)`. So `(f,z) ↦ (ρ(f),z)` is a homomorphism from `G` to `W ⋊ Z`, where `Z` acts by multiplication with `θ`.

Suppose that it is trivial on `g = (f,z) ≠ 1` with `|g| ≤ n`. Then `z = 0`, `f ≠ 0`, and `ρ(X^i f) = θ^iρ(f) = 0` for all `i`. So by (1) there is such an `f` whose first lamp that is on is at the place 0, and with `2(r-1) + wt(f) ≤ n`. There are at most `V_r` of them for each `r`, and `r ≤ n/2 + 1`. For fixed `f` with this `r` the polynomials `f_j` have degree at most `r-1` and are not all 0. So at most `r-1` elements `θ` are zeros of all of them, and for every other `θ` exactly `q^{m(M-1)}` of the choices of `(b_1,...,b_M)` give `ρ(f) = 0`. Together these are at most

`(q^m-1)·q^{m(M-1)} + (r-1)·q^{mM} ≤ r·q^{mM}`

of the `(q^m-1)·q^{mM}` choices. So the probability that there is a bad `f` is at most `Σ_r r·V_r/(q^m-1) < 1`. ∎

## 4. Theorem B

*The upper bound for `χ_n`.* Give `(f,z)` the colour `(ρ(f), z mod n+1)`. Let `(f,z)` and `(f',z')` have distance at most `n` and the same colour. Then `|z-z'| ≤ n`, so `z = z'`. The element `(f,z)^{-1}(f',z) = (X^{-z}(f'-f), 0)` has length at most `n`, and `ρ(X^{-z}(f'-f)) = 0`. By the Lemma it is 1. So `χ_n ≤ (n+1)q^m`, and `log χ_n ≤ n·log(1/x) + O(log n)`.

*The lower bound.* Let `k = ⌊(n+2)/(M+2)⌋`. Two elements `(f,0)`, `(f',0)` with lamps on only at the places `0,...,k-1` have distance at most `2(k-1) + Mk ≤ n`. So `χ_n ≥ q^{Mk}`, and `log χ_n ≥ Ms·n/(M+2) - O(1)`.

*The painting.* Let `Q` be the image of `G` in `W ⋊ Z`. An element of `Q` of length at most `n` is `(w,z)` with `|z| ≤ n`, so `V ≤ (2n+1)q^m` and `log V ≤ n·log(1/x) + O(log n)`. Let `ε' < ε`, and let `R` be the smallest number with `(1-ε')β(R) ≥ log V`. `G` has exponential growth, so `R = O(log n)` and `2R ≤ n` for large `n`; and `β(R)` is large, because `V ≥ β(⌊n/2⌋)`: the map `G → Q` is injective on `B(⌊n/2⌋)`. By the Proposition there is a painting `c` with `R_c(n) ≤ R`, and

`β(R_c(n)-1) ≤ β(R-1) < (1-ε')^{-1} log V ≤ (1-ε)^{-1} n·log(1/x)`

for large `n`.

*The size of `x`.* By the equation for `x`,

`2 log(1/x) = M log(1+(q-1)x) ≤ M log(qx) + M log(1+1/(qx)) = Ms - M log(1/x) + M log(1+1/(qx))`.

So `log(1/x) ≤ (M/(M+2))·(s + log(1+1/(qx)))`. If `s ≥ M`, then `qx > 1`: otherwise `1 = x²(1+(q-1)x)^M ≤ q^{-2}·2^M ≤ q^{-1}`. So `log(1/x) ≤ (Ms/(M+2))(1+1/s)`. ∎

*One painting for all `n`.* If `s ≥ M`, then `log β(n) ≤ (M(1+s)/(M+1))·n + O(log n)`; this is proved in [some-lamplighters-need-nearly-the-whole-distance](some-lamplighters-need-nearly-the-whole-distance.md), with `L = F_q`. Together with the lower bound for `χ_n` this gives the factor on the page.

## 5. The usual lamplighter group

For `q = 2`, `M = 1` the equation is `x²(1+x) = 1`. With `ψ = 1/x` it says `ψ³ = ψ + 1`, so `ψ = 1.32471...` and `log ψ = 0.40568...`.

For the lower bound let `r = ⌊2n/5⌋`, and consider the `2^r` elements `(f,0)` with lamps on only at the places `0,...,r-1`. Two of them have distance at most `2(r-1)` plus the number of lamps in which they differ. So two of them with the same colour differ in at least `d = n - 2r + 3` lamps. Since `2d - r = 2n - 5r + 6 ≥ 6`, the bound of Plotkin says that at most `2d/(2d-r) ≤ d/3 ≤ (n+23)/15 ≤ n/2` of them have the same colour, if `n ≥ 4`. So `χ_n ≥ 2^{r+1}/n`, and `log χ_n ≥ 0.4·n - log n`. For `n ≤ 3` this is trivial. ∎

*A better constant.* Take `r ≈ 0.40275·n` instead, so `d/r ≈ 0.4829`. The first linear programming bound of McEliece, Rodemich, Rumsey and Welch (1977) says that at most `2^{(H(½ - √(δ(1-δ))) + o(1))r}` words of length `r` differ pairwise in at least `δr` letters, where `H` is the binary entropy. This gives `log χ_n ≥ (0.4012 - o(1))·n`, and `0.40568.../0.4012 < 1.012`.

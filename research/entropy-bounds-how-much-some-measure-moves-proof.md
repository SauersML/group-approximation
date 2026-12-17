---
rg: 2
id: entropy-bounds-how-much-some-measure-moves-proof
kind: route
title: "If no measure is good, separation of convex sets gives weights on the generators; following all words with these weights produces more separated points than the entropy allows"
target: entropy-bounds-how-much-some-measure-moves
requires: []
---

Notation as in the claim. `P(X)` is the set of probability measures on `X`; it is convex and compact in the weak topology. All functions are real and continuous.

## 1. The measure exists

The condition `s_*μ <= e^ε μ` means: the integral of `f(sx) - e^ε f(x)` with respect to `μ` is at most 0 for all `f >= 0`. So it is preserved by weak limits. Hence it is enough to find `μ` for every `ε > h`; a limit for `ε -> h` then serves for `h`.

Let `ε > h`, and suppose that there is no such `μ`.

**Step 1: weights.** *There are functions `f_s > 0`, `s` in `S`, with*

    sum over s of f_s(sx)  >  e^ε F(x)   for all x in X,   where F = sum over s of f_s.        (3)

*Proof.* For a tuple `f = (f_s)` of functions `f_s >= 0` let `Φ(μ,f)` be the sum over `s` of the integrals of `f_s(sx) - e^ε f_s(x)` with respect to `μ`. By assumption each `μ` has an `f` with `Φ(μ,f) > 0`, and the same `f` serves all measures near `μ`. As `P(X)` is compact, there are finitely many tuples `f^1, ..., f^k` such that for each `μ` some `Φ(μ,f^i)` is positive. So the set of the vectors `(Φ(μ,f^1), ..., Φ(μ,f^k))`, `μ` in `P(X)`, which is compact and convex, does not meet the closed convex cone of the vectors without positive entries. Separate the two sets by a linear form: there are numbers `λ_i >= 0` with `sum of λ_i Φ(μ,f^i) > 0` for all `μ`. Take `f = sum of λ_i f^i`, and for `μ` the point masses. This gives (3) with `f_s >= 0`. By compactness the difference of the two sides of (3) has a positive minimum. So a small positive constant can be added to all `f_s`. ∎

**Step 2: words.** Put `p_s = f_s / F`. Then `p_s > 0`, the sum of the `p_s` is 1 at each point, and (3) says `e^ε F(x) < sum over s of p_s(sx) F(sx)`. Apply this `n` times. For a word `w = (s_1, ..., s_n)` let `y_w = s_n ... s_1 x`, and

    P_w(y) = p_(s_n)(y) · p_(s_(n-1))(s_n^-1 y) · ... · p_(s_1)(s_2^-1 ... s_n^-1 y).

Then

    e^(εn) F(x)  <=  sum over all w of P_w(y_w) F(y_w).                                         (4)

For each fixed `y` the sum of `P_w(y)` over all `w` of length `n` is 1: sum first over `s_1`, which occurs in the last factor only, then over `s_2`, and so on.

**Step 3: separated points.** Let `δ > 0`, and let `ω(δ)` be the largest value of `|log p_s(y) - log p_s(z)|` for `s` in `S` and `d(y,z) <= δ`. It tends to 0 for `δ -> 0`. Let `y_1, ..., y_N`, `N = s(n,δ)`, be a largest set of points such that any two of them are moved to a distance of at least `δ` by some product of at most `n` elements of `S`. So for each `w` there is an `i` with `d(g y_w, g y_i) < δ` for all `g` with `|g| <= n`. The factors of `P_w` are values at points `g y` with `|g| < n`. So `P_w(y_w) <= e^(nω(δ)) P_w(y_i)`. By (4) and Step 2,

    e^(εn) min F  <=  max F · e^(nω(δ)) · sum over i and w of P_w(y_i)  =  max F · e^(nω(δ)) · s(n,δ).

So `ε <= ω(δ) + limsup (1/n) log s(n,δ)` for every `δ`. For `δ -> 0` this gives `ε <= h`, a contradiction. ∎

The second inequality of the theorem follows by induction on `|g|`.

## 2. The numbers (1) and (2)

As `s` and `s^-1` are in `S`, we have `e^-h μ <= s_*μ <= e^h μ`. So `r = ds_*μ/dμ` has values between `e^-h` and `e^h`, and its integral is 1. On this interval the convex function `|r-1|` lies below its chord, and the concave function `r^(1/2)` lies above its chord. So the integrals are at most, or at least, the values of the chords at `r = 1`. This is the case in which `r = e^h` on a set of measure `p = 1/(1+e^h)` and `r = e^-h` on the rest. It gives

    p(e^h - 1) + (1-p)(1 - e^-h)  =  2(e^h - 1)/(e^h + 1)  =  2 tanh(h/2),
    p e^(h/2) + (1-p) e^(-h/2)    =  2e^(h/2)/(e^h + 1)    =  1/cosh(h/2).

## 3. Free groups: the factor cannot be smaller

Let `X` be the set of infinite reduced words in the free generators and their inverses, with distance `2^-k` for two words whose longest common beginning has length `k`.

*The entropy is `log(2r-1)`.* Take words that begin with all the different reduced words of length `n+1`. If two of them have the longest common beginning `u`, then `|u| <= n`, and `u^-1` moves them to distance 1. So `s(n,1) >= 2r(2r-1)^n`. On the other hand, two words with the same beginning of length `n+m` still have a common beginning of length at least `m` after a product of at most `n` generators. So `s(n,δ) <= 2r(2r-1)^(n+m-1)` if `2^-m < δ`.

*Every measure is moved by the factor `2r-1`.* Let `s_*μ <= e^ε μ` for all `s` in `S`. For a letter `s` let `[s]` be the set of the words that begin with `s`. Then `s^-1 [s]` is the complement of `[s^-1]`, so

    1 - μ([s^-1])  =  s_*μ([s])  <=  e^ε μ([s]).

The sum over all `2r` letters gives `2r - 1 <= e^ε`. ∎

## 4. Use 1

Let the action be topologically amenable. The measure `μ` of the theorem is quasi-invariant, and the action on `(X,μ)` is amenable in the sense of Zimmer. For `g` in `G` put `(π(g)f)(x) = f(g^-1 x) · (dg_*μ/dμ)(x)^(1/2)` on `L^2(X,μ)`. This unitary representation is weakly contained in the regular representation `λ` (Kuhn; Anantharaman-Delaroche). Let `M` be the mean of the `π(s)`, `s` in `S`. Then `|M|` is at most the norm of the mean of the `λ(s)`, and this norm is the spectral radius `ρ`, as `S` is symmetric (Kesten). For the constant function 1 we have by (2)

    ρ  >=  |M|  >=  <M1, 1>  =  mean over s of the integral of (ds_*μ/dμ)^(1/2) dμ  >=  1/cosh(h/2).

So `cosh(h/2) >= 1/ρ`. ∎

*Free groups.* For `ρ = (2r-1)^(1/2)/r` we have `1/ρ^2 - 1 = (r-1)^2/(2r-1)`. So `e^(arccosh(1/ρ)) = (r + r - 1)/(2r-1)^(1/2) = (2r-1)^(1/2)`.

*Genus two.* For `ρ = 0.662816` we have `(1 - ρ^2)^(1/2) = 0.74878`, so `e^(arccosh(1/ρ)) = 1.74878/0.662816 = 2.63841`, with the square 6.9612. The bound falls when `ρ` grows, so it holds for the true `ρ` too. The action of `G` on the circle at infinity is amenable, because the circle is a quotient of `PSL_2(R)` by an amenable closed subgroup. For its entropy use the circle as the boundary of the hyperbolic group `G`. If geodesic rays from 1 to two points pass through the same element of length `n+m`, their Gromov product is at least `n+m` up to a constant of the space, and after a product of at most `n` generators it is still at least `m` up to this constant. So `s(n,δ)` is at most the number of elements of length `n+m`, where `m` depends only on `δ`. So the entropy is at most the growth rate `log 6.9798...`. ∎

Uses 2 and 3 are proved on the claim page.

## 5. A second proof of the theorem

*By nov-4. For `h = 0` compare Section 5 of the paper of Ghys, Langevin and Walczak.* Let `c > h`. Call a set `(n,δ)`-separated if any two of its points are moved to a distance of at least `δ` by some product of at most `n` elements of `S`. For continuous `f >= 0` put

    L_δ(f) = (1/Z) · sum over n >= 0 of e^(-cn) · sup over (n,δ)-separated A of (sum over a in A of f(a)),

where `Z` is the sum of `e^(-cn) s(n,δ)`. It is finite, since `s(n,δ)` grows at most at the rate `h < c`. We have `L_δ(1) = 1`, and `L_δ` is monotone and subadditive, with `L_δ(tf) = t L_δ(f)` for `t >= 0`. Two more properties:

- *`L_δ(f + f') = L_δ(f) + L_δ(f')` if the supports have distance at least `δ`*, because the union of an `(n,δ)`-separated set in one support and one in the other is `(n,δ)`-separated.
- *`L_δ(f∘s) <= e^c L_δ(f)` for `s` in `S`*, because `sA` is `(n+1,δ)`-separated if `A` is `(n,δ)`-separated.

Let `L` be a limit of the `L_δ` for `δ -> 0` along an ultrafilter. It has all these properties, the first one for any two functions with disjoint supports. For compact `K` let `λ(K)` be the infimum of `L(f)` over the continuous `f >= 0` with `f >= 1` on `K`. Then `λ` is monotone and subadditive, `λ(X) = 1`, and `λ(K ∪ K') = λ(K) + λ(K')` for disjoint `K, K'`: multiply `f` by two cut-off functions with disjoint supports. So `λ` is a content, and there is a Borel probability measure `μ` for which `μ(U)` is the supremum of `λ(K)` over the compact `K` in `U`, for all open `U`. From `λ(s^-1 K) <= e^c λ(K)` we get `μ(s^-1 U) <= e^c μ(U)` for open `U`, and by regularity `s_*μ <= e^c μ`. A weak limit for `c -> h` serves for `h`. ∎

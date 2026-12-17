---
rg: 2
id: untwisting-a-central-extension-costs-its-distortion-proof
kind: route
title: "Read B along a short word for a large power of e; and choose lifts piece by piece in growing partitions"
target: untwisting-a-central-extension-costs-its-distortion
requires: []
---

The notation is that of the claim. `π: E -> Γ` is the projection.

## Part 1: the lower bound

From the first equation `B(1, x) = 0`, so `B(s^-1, y) = -B(s, s^-1 y)`, and `B(e^m, x) = m`. Let `t_1 t_2 ... t_n` be a word that represents `e^m`, where each `t_i` is a generator or the inverse of one. Then for almost all `x`

```text
m  =  B(e^m, x)  =  sum over i of  B(t_i, t_(i+1) ... t_n x).
```

Each term is, up to its sign, a value of some `B(s, .)` at a point that is the image of `x` under an element of `Γ`. If one of the terms is at least `m` in absolute value, then the sum of the minima with `m` is at least `m`; if not, the minima change nothing. So in both cases `m` is at most the sum of `min(|B(t_i, ...)|, m)`. Integrate; the measure is invariant. This is the inequality of part 1.

Now let `D > 1` and `|e^m| <= C m^(1/D)` for infinitely many `m`, and suppose that all `B(s, .)` are in `L^p` for `p = 1/D`. The functions `m^(-(1-p)) min(|B(s, .)|, m)` tend to 0 almost everywhere for `m -> ∞`, and they are at most `|B(s, .)|^p`. By dominated convergence `∫ min(|B(s, .)|, m) dμ = o(m^(1-p))`. So for these `m` the inequality gives `m <= C m^(1/D) o(m^(1-1/D)) = o(m)`. Contradiction. QED

## Part 2: the upper bound

Let `S` be the image of the generators of `E` in `Γ`, and `V(r)` the size of the ball of radius `r` in `Γ`. Since `Γ` is virtually nilpotent, `V(r)` lies between two multiples of `r^d` for `r >= 1` (Y. Guivarc'h, H. Bass). For two points of one orbit let `dist(x, γx) = |γ|`. This is well defined because the action is free.

**Partitions with few cuts.** *There are measurable partitions `Q_n` of `X`, `n >= 1`, such that each piece lies in one orbit and has diameter at most `2^(n+2)`, and such that*

```text
μ{ x : x and sx lie in different pieces of Q_n }  <=  C 2^(-n)     for all s in S.
```

Let `R = 2^n`. Take a measurable set `N` in `X` such that two points of `N` in one orbit have distance larger than `R`, and such that every `x` has distance at most `R` from some point of `N`. Give the points of `N` finitely many colours, measurably, such that points of `N` with distance at most `4R + 2` have different colours. Both are possible by A. Kechris, S. Solecki and S. Todorcevic (1999), since the graphs in question have bounded degrees. For a whole number `r` with `R <= r < 2R` put `x` into the piece of that point `y` of `N` with `dist(x, y) <= r` whose colour is the smallest. All such `y` have different colours, since their distances are at most `2r <= 4R`. So this is a measurable partition, and the pieces have diameter at most `2r <= 4R`.

If `x` and `sx` lie in different pieces, there is a `y` in `N` with `dist(x, y) <= r < dist(sx, y)` or the other way round. (If not, the same points `y` compete for both.) Then `dist(x, y)` is `r` or `r + 1`. For given `x` there are at most `K` points of `N` with distance at most `2R` from `x`, where `K` does not depend on `x` and `R`: the balls of radius `R/2` round these points are disjoint and lie in the ball of radius `3R` round `x`, and `V(3R)/V(R/2)` is bounded. Each such `y` is counted for at most two values of `r`. So the sum over the `R` values of `r` of the measure in question is at most `2K`, and for one `r` it is at most `2K/R`, for one `s`. Taking the sum over all `s` in `S` first, we find one `r` that serves all `s`, with `C = 2K |S|`.

**Growing partitions.** Let `P_n` be the common refinement of `Q_n, Q_(n+1), ...`: two points are in one piece of `P_n` if they are in one piece of each `Q_j`, `j >= n`. Then every piece of `P_n` lies in a piece of `P_(n+1)`, its diameter is at most `2^(n+2)`, so it is finite, and

```text
μ{ x : x and sx lie in different pieces of P_n }  <=  2C 2^(-n).                   (1)
```

The sum over `n` of these numbers is finite. So for almost all `x` and all `s` the points `x` and `sx` are in one piece of `P_n` for all large `n`, and then the same holds for `x` and `γx` for every `γ` in `Γ`.

**The lifts.** In each piece of `P_n` choose one point, its root, measurably in `x`; let `r_n(x)` be the root of the piece of `x`. For two points `y, y'` of one orbit let `a(y, y')` be an element of `E` of smallest length with `a(y, y') y' = y`, the first one in a fixed list. Its length is `dist(y, y')`, since each generator of `Γ` in `S` has a generator of `E` above it. Put

```text
λ_1(x) = a(x, r_1(x)),          λ_(n+1)(x) = λ_n(x) a(r_n(x), r_(n+1)(x)).
```

Then `λ_n(x) r_n(x) = x`. The points `r_n(x)` and `r_(n+1)(x)` lie in one piece of `P_(n+1)`. So the lengths add up to

```text
|λ_n(x)|  <=  2^3 + 2^4 + ... + 2^(n+2)  <=  2^(n+3).                             (2)
```

**The untwisting.** Let `g` be in `E`, and let `n` be so large that `x` and `gx` are in one piece of `P_n`, with the root `r`. The element `λ_n(gx)^-1 g λ_n(x)` leaves `r` fixed. The action of `Γ` is free, so this element lies in `<e>`. Let `B(g, x)` be the number with

```text
λ_n(gx)^-1  g  λ_n(x)  =  e^(B(g, x)).                                            (3)
```

It does not depend on `n`: from `n` to `n + 1` both `λ_n(x)` and `λ_n(gx)` are multiplied from the right by the same element `a`, and `a^-1 e^k a = e^k`. For `g, g'` in `E` and large `n` the product of (3) for `(g, g'x)` and for `(g', x)` is (3) for `(gg', x)`, so `B(gg', x) = B(g, g'x) + B(g', x)`. And `B(e, x) = 1`, since `ex = x`. So `B` is an untwisting with whole numbers as values.

**Its size.** Let `s` be a generator of `E`, and let `n` be the first number such that `x` and `sx` are in one piece of `P_n`. By (2) and (3) the length of `e^(B(s, x))` is at most `2^(n+4) + 1 <= 2^(n+5)`. By assumption `|e^k| >= c |k|^(1/D)`, so `|B(s, x)| <= C' 2^(nD)`. By (1) the first number is `n >= 2` with probability at most `2C 2^(-(n-1))`. So

```text
∫ |B(s, x)|^p dμ  <=  C' ^p ( 2^(Dp) + sum over n >= 2 of  4C 2^(-n) 2^(nDp) ),
```

and this is finite for `p < 1/D`. For products of generators and their inverses the same follows from the first equation, from `(a + b)^p <= a^p + b^p` for `p <= 1`, and from the invariance of the measure. (If `D = 1`, this covers all `p < 1`.) QED

## The examples

*`Z^2`.* In the Heisenberg group, with `xy = yxe`, we have `x^n y^n x^-n y^-n = e^(n^2)`. Every power `e^k` with `|k| <= n^2` has length at most a constant times `n`, and a word of length `n` represents `y^j e^k x^i` with `|k| <= n^2`. So `D = 2`.

*Commutators of commutators.* Let `N` be free abelian with the basis `b_1, ..., b_D`, and let `x` act on it by `x b_i x^-1 = b_i b_(i+1)` for `i < D`, and `x b_D x^-1 = b_D`. Let `E` be the semidirect product, and `e = b_D`. For `D = 2` this is the Heisenberg group. The distortion exponent of `e` is `D`:

- A word of length `n` in `x` and `b_1` that lies in `N` is a product of at most `n` elements `x^i b_1^(±1) x^-i` with `|i| <= n`, and the exponent of `b_D` in `x^i b_1 x^-i` is the binomial number `i` over `D - 1`, at most a constant times `n^(D-1)`. So `|k| <= C n^D` if `e^k` has length `n`.
- The product over `i = 0, ..., D-1` of `x^(ni) b_1^(±(D-1 over i)) x^(-ni)`, with alternating signs, is `e^(±n^(D-1))`, since a difference of order `D - 1` of a polynomial of degree `D - 1` is constant. With `b_1^n` in place of `b_1` it is `e^(±n^D)`, with a length of at most a constant times `n`. All other powers follow. Let `f(k) = |e^k|`, `k >= 1`, and let `n` be the whole part of `k^(1/D)`. Then `k - n^D < (n+1)^D - n^D <= D 2^(D-1) n^(D-1)`. So `k = (n + q) n^(D-1) + r` with `0 <= q <= D 2^(D-1)` and `0 <= r < n^(D-1)`. With `b_1^(n+q)` in place of `b_1` the word above gives `e^(±(n+q) n^(D-1))` with a length of at most `C n`. So `f(k) <= C k^(1/D) + f(r)` with `r < k^(1-1/D)`. Let `C'` be at least `2C` and at least all `f(k)/k^(1/D)` with `k < 2^(D^2)`. For `k >= 2^(D^2)` we have `k^((1-1/D)/D) <= k^(1/D)/2`, so by induction `f(k) <= C k^(1/D) + (C'/2) k^(1/D) <= C' k^(1/D)`.

## The case `D = 1`

Let `Γ` be virtually nilpotent and `D = 1`. Let `E_0` be a torsion-free nilpotent subgroup of finite index `j` in `E`. No power of `e` except 1 lies in the commutator subgroup of `E_0`: otherwise by the length formula `D` would be at least 2. The commutator subgroup has finite index in the group of all elements of `E_0` that have a power in it, so there is a homomorphism `f` from `E_0` to `R` that is not 0 on the powers of `e` in `E_0`. The transfer from `E` to the abelian quotient of `E_0` sends the central element `e` to the class of `e^j`. Followed by `f` and divided by `f(e^j)`, it is a homomorphism from `E` to `R` with the value 1 at `e`.

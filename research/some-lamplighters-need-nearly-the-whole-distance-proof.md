---
rg: 2
id: some-lamplighters-need-nearly-the-whole-distance-proof
kind: route
title: "All settings of the lamps in a street of suitable length have distance at most n from each other, and the logarithm of their number is nearly that of a ball of radius n, if the lamps are chosen suitably"
target: some-lamplighters-need-nearly-the-whole-distance
requires: []
---

Logarithms have base 2.

If all places at distance at most `n` have different views of radius `R`, then `2^{β(R)} ≥ |A|` for every set `A` of diameter at most `n`.

Let `L` be a finite group, `s = log|L|`, and let `M ≤ s` be a positive integer. Let `K = L^M` and `G = K ≀ Z`, with the generators `t^{±1}` (one step) and all nontrivial elements of each single one of the `M` factors of `K` (change one of the `M` lamps at the place where you are). We write the elements as `(f,z)`: `f` is the setting of the lamps, `z` the position.

*A large set.* Let `k ≥ 1`, and let `A` be the set of all `(f,0)` such that `f` is trivial outside of the places `0,...,k-1`. Then `log|A| = Mks`. To get from one element of `A` to another one, walk from 0 to `k-1` and back, and change on the way each of the `Mk` lamps at most once. So the diameter of `A` is at most `2(k-1) + Mk`. For given `n` let `k` be the largest integer with `(M+2)k - 2 ≤ n`. Then

`β(R_c(n)) ≥ Mks ≥ (Ms/(M+2))·n - O(1)` for every painting `c`.

*Balls.* Let `(f,z)` have length at most `m`. A shortest way visits an interval of `r` places, which contains 0 and `z`. Let `w` be the number of lamps in it that `f` changes. Then `r - 1 + w ≤ m` and `w ≤ Mr`. For given interval, `z` and `w` the number of possible `f` is at most `C(Mr,w)·2^{sw} ≤ 2^{Mr+sw}`. Let `α = M(1+s)/(M+1)` and `γ = (s-M)/(M+1) ≥ 0`. Then `Mr + sw = α(r+w) - γ(Mr-w) ≤ α(m+1)`. There are only polynomially many choices of the interval, `z` and `w`, so

`log β(m) ≤ αm + O(log m)`.

With `m = ⌊n/2⌋` we get

`β(R_c(n)) / log β(⌊n/2⌋) ≥ 2·(M+1)/(M+2)·s/(1+s) - o(1)`,

and with `m = n` half of this for `log β(n)`. For large `M` and `s ≥ M` this is as close to 2, respectively to 1, as we like. ∎

*The usual lamplighter group.* Let `G = Z/2 ≀ Z` with the generators `t^{±1}` and `a` (switch the lamp where you are). Let `s = ⌊2n/5⌋`, and consider the `2^s` places `(f,0)` with `f` supported in `{0,...,s-1}`. The distance of `(f,0)` and `(f',0)` is at most `2(s-1)` plus the number of places where `f` and `f'` differ. So if all places at distance at most `n` have different views, then the `f` with a given view differ pairwise at `d = n - 2s + 3` places at least. Since `2d - s = 2n - 5s + 6 ≥ 6`, the bound of Plotkin says that there are at most `2d/(2d-s) ≤ d/3 ≤ (n+23)/15 ≤ n/2` of them, if `n ≥ 4`. So `2^s ≤ (n/2)·2^{β(R_c(n))}`, and `β(R_c(n)) ≥ ⌊2n/5⌋ + 1 - log n ≥ 2n/5 - log n`. For `n ≤ 3` this is trivial.

The growth rate of `G` is the golden ratio `φ` (Parry, Trans. Amer. Math. Soc. 331 (1992), 751–759). Indeed let `y = 1/φ`, so `y(1+y) = 1`. For a given interval of `r` places the number of all `f` on it with `r-1+w ≤ m`, where `w` is the number of lamps that are on, is at most `Σ_f y^{w+r-1-m} = y^{-(m+1)}(y(1+y))^r = φ^{m+1}`; and there are only polynomially many choices of the interval and the position. In the other direction the ways that only go to the right give at least a constant times `φ^m` elements. So `log β(⌊n/2⌋) = (0.347... + o(1))n`, and `0.4/0.347... = 1.15...`.

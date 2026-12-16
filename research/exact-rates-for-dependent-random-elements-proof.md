---
rg: 2
id: exact-rates-for-dependent-random-elements-proof
kind: route
title: "Remove walkers that alone use an edge once; the remaining tuples use every edge of a graph of rank i at least twice, and there are at most polynomially many times max(2i-1, √(2R-1))^L of them with total length L; multiply by the pointwise bound for the walk; compare the rates by a concavity argument"
target: exact-rates-for-dependent-random-elements
requires: [random-elements-are-independent-like-vectors]
---

Notation as in the claim. `T` is the Cayley graph of `F`, a `2R`-regular tree, and `|g|` is the length of the reduced word of `g`. The rank of a free group is written `rk`.

## 1. Graphs

Let `H ≤ F` be a subgroup of finite rank `i`. The graph `H\T` has the base point `H`. Let `Γ_H` be the smallest connected subgraph that contains the base point and all closed paths without backtracking that start and end at the base point. It is finite, its fundamental group at the base point is `H`, and `rk H = i`. An element `g ∈ H` is the same as a closed path without backtracking in `Γ_H` that starts and ends at the base point, and `|g|` is its length. Each vertex of `Γ_H` other than the base point has degree at least 2.

**(1)** *Let `e` be an edge of `Γ_H`. The elements of `H` whose paths do not use `e` lie in a subgroup of rank at most `i - 1`.* *Proof.* If `Γ_H` without `e` is connected, its fundamental group has rank `i - 1`. If not, then the part without the base point is not a tree, because otherwise `Γ_H` would not be the smallest graph. So the part with the base point has rank at most `i - 1`. ∎

We say that a tuple `(g_1, ..., g_m)` of elements of `H` is *heavy* in `H` if the paths of `g_1, ..., g_m` together use each edge of `Γ_H` at least twice (each passage counts, in both directions). For `H = 1` this is the tuple `(1, ..., 1)`.

**(2)** *Let `r(g_1, ..., g_j) ≤ k`. Then there are a number `i` with `0 ≤ i ≤ k`, a subset of at least `j - k + i` of the indices, and a subgroup `H` of rank `i` such that the elements with these indices are a heavy tuple in `H`.*

*Proof.* Induction on `j`; for `j = 0` there is nothing to show (`i = 0`, the empty tuple). Let `r = r(g_1, ..., g_j)` and let `H` be a subgroup of rank `r` that contains all `g_a`. If the tuple is heavy in `H`, take `i = r`. If not, there is an edge that is used at most once. By (1) and because `r` is smallest, it is used exactly once, by one `g_a`. By (1) the other `j - 1` elements have rank at most `r - 1`. By induction (with `r - 1` in the place of `k`) there are `i ≤ r - 1` and at least `(j - 1) - (r - 1) + i = j - r + i ≥ j - k + i` of them that are heavy in a subgroup of rank `i`. ∎

## 2. The count

**(3) Lemma.** *For all `R`, `m`, `i` with `1 ≤ i ≤ R` and `m ≥ 1` there is a constant `C` such that for all `L ≥ 1` the number of tuples `(g_1, ..., g_m)` with `|g_1| + ... + |g_m| = L` that are heavy in some subgroup of rank `i` is at most `C·L^C·w_i^L`.* (For one word this is Proposition 4.3 of Puder, arXiv:1212.5216, with the same proof.)

*Proof.* Let the tuple be heavy in `H`. We forget the vertices of degree 2 of `Γ_H` other than the base point. This gives a graph `Θ` whose vertices have degree at least 3, except perhaps the base point. The sum of `degree - 2` over its vertices is `2i - 2`. So the number `s` of edges of `Θ` is at most `3i - 1`, and there are only finitely many graphs `Θ`. Let the edge number `a` of `Θ` consist of `ℓ_a ≥ 1` edges of `Γ_H`, and let it be used `u_a ≥ 2` times. Then `L = Σ u_aℓ_a`.

The tuple is determined by the following data: `Θ`; the numbers `ℓ_a` and `u_a` (at most `L^{2s}` possibilities); the letters on the edges of `Γ_H` (at most `Π (2R)q^{ℓ_a - 1}` possibilities, because the letters on a long edge form a reduced word); and the paths in `Θ`. The number of tuples of `m` closed paths without backtracking in `Θ` with `Σ u_a` steps altogether is at most `C'L^m(2i-1)^{Σu_a}`. *Proof of this:* If the base point has degree at least 2, then no degree is larger than `2i`, so for each step except the first ones there are at most `2i - 1` possibilities. If the base point has degree 1, then a nontrivial path begins and ends with the edge at the base point, and between these two steps it stays in the rest of `Θ`. In this rest no degree is smaller than 2, so none is larger than `2i`. The factor `L^m` counts the lengths of the single paths.

So for given `Θ`, `ℓ`, `u` the number of tuples is at most `C''L^m·q^{Σ(ℓ_a - 1)}·(2i-1)^{Σu_a}`. Now `2i - 1 ≤ w_i` and `q ≤ w_i² ≤ w_i^{u_a}`. So this is at most `C''L^m·w_i^{Σu_a(ℓ_a-1) + Σu_a} = C''L^m·w_i^L`. ∎

## 3. The walk

**(4)** *For all `w ≥ 1` and `g ∈ F`, with `μ = w + q/w`:*

`P(X_n = g) ≤ (μ/2R)^n·w^{-|g|}` *and* `P(X_t = g) ≤ e^{-(2R-μ)t}·w^{-|g|}`.

*Proof.* Let `h(g) = w^{-|g|}` and let `(Af)(g)` be the sum of `f` over the `2R` neighbours of `g`. For `g ≠ 1` one neighbour is shorter and `q` are longer, so `(Ah)(g) = (w + q/w)h(g)`. And `(Ah)(1) = (q+1)/w ≤ w + q/w`. So `Ah ≤ μh`. The indicator function of 1 is at most `h`. So `A^n` applied to it is at most `μ^nh`. The second statement follows with the exponential series. ∎

**(5)** *Let `1 ≤ i ≤ R` and `m ≥ 1`. The places of `m` walkers are heavy in some subgroup of rank `i` with probability at most `C(n+1)^C(μ_i/2R)^{mn}` after `n` steps and at most `C(t+1)^Ce^{-m(2R-μ_i)t}` at time `t`.* *Proof.* In steps the total length `L` is at most `mn`. By (3) and by (4) with `w = w_i` the probability is at most `Σ_{L ≤ mn} C(L+1)^Cw_i^L·(μ_i/2R)^{mn}w_i^{-L}`. In time the same holds for the part with `L ≤ Kt`. The total number of steps has a Poisson distribution with mean `2Rmt`, so it is larger than `Kt` with probability at most `e^{-2Rmt}`, if `K` is large enough. ∎

For `i = 0` the places of `m` walkers are heavy if all are at 1. The probability is `P(X = 1)^m`; it is 0 for odd `n`, and by (4) at most `(μ_0/2R)^{mn}` or `e^{-m(2R-μ_0)t}`.

**(6)** *Let `i ≥ 0` and `H_i = ⟨a_1, ..., a_i⟩`, where `a_1, ..., a_R` is the free basis. Then `P(X_t ∈ H_i) = e^{-(2R-μ_i+o(1))t}`, and `P(X_n ∈ H_i) = (μ_i/2R + o(1))^n` for all `n` if `i ≥ 1`, and for even `n` if `i = 0`.*

*Proof.* The coset `H_iX` is the simple random walk on the connected graph `H_i\T`. If `i ≥ 1`, this graph has a loop at the starting point, so the probability to be there after `n + 1` steps is at least `i/R` times the one after `n` steps, and odd `n` are no problem. So the probability to be at the starting point has the exponential rate that belongs to the norm of `A` on `ℓ²(H_i\T)`. Since `A` has nonnegative entries, its norm is the largest point of its spectrum. It is at most `μ_i` by (4') and (5) in the proof of `random-elements-are-independent-like-vectors` for `1 ≤ i ≤ R-1`; for `i = 0` it is `2√q` (Kesten), and for `i = R` the graph has one vertex. It is at least `2√q`, because the graph contains arbitrarily large balls of the tree (for `i < R`). And if `2i - 1 > √q`, let `z = 1/(2i-1)` and `φ = z^d`, where `d` is the distance from the base point. At the base point `Aφ = 2i + (2R-2i)z = 2i - 1 + (2R-1)z = μ_i`, and elsewhere `Aφ = (1/z + qz)φ = μ_iφ`. Since `qz² < 1`, `φ` is in `ℓ²`. So the norm is `μ_i`. ∎

## 4. Theorem 1

*Upper bound.* If the rank is at most `k`, then by (2) for some `i ≤ k` some `m ≥ j - k + i` of the places are heavy in a subgroup of rank `i`. There are finitely many choices for `i` and for the set of walkers. By (5) each has at most the probability in the theorem, up to a power of `t` or `n`. (`μ_i ≤ 2R`, so larger `m` are no problem.)

*Lower bound.* Let `0 ≤ i ≤ k`. If the first `j - k + i` walkers are in `H_i`, then all `j` places are in a subgroup of rank at most `i + (k - i) = k`. By (6) this has the probability in the theorem. (`j - k + i ≤ j`.) ∎

## 5. Theorem 2

First: *if `r(g_1, ..., g_j) = j`, then the `g_a` are a free basis of `H = ⟨g_1, ..., g_j⟩`.* For `rk H ≥ j` by the definition of `r`, and `H` is generated by `j` elements; a free group of rank `j` that is generated by `j` elements has these elements as a basis.

**(7)** *For `1 ≤ i ≤ R - 1` we have `(i + 1)(2R - μ_i) > 2R - μ_0`.*

*Proof.* Note `2R - μ_0 = q + 1 - 2√q = (√q - 1)² > 0`. If `w_i = √q`, then `μ_i = μ_0`, and the claim is clear. Otherwise let `u = 2i - 1`, so `√q < u ≤ q - 2`, and `q ≥ 5`. Then `2R - μ_i = q + 1 - u - q/u = (q-u)(u-1)/u` and `i + 1 = (u+3)/2`. So the left side is

`f(u) = (q - u)·(u/2 + 1 - 3/(2u))`.

On the interval `[√q, q-2]` both factors are positive and concave. So `log f` is concave, and the minimum of `f` is at an end of the interval. There

`f(√q) = (√q-1)²(√q+3)/2 > (√q-1)²`, and `f(q-2) = (q+1)(q-3)/(q-2) = q + 1 - (q+1)/(q-2) > q + 1 - 2√q`,

because `(q+1)/(q-2) ≤ 2 < 2√q` for `q ≥ 5`. ∎

Now let `2 ≤ j ≤ R`, and let the places be dependent, so `r ≤ j - 1`. By (2) with `k = j - 1` there is an `i ≤ j - 1` such that at least `i + 1` of the places are heavy in a subgroup of rank `i`. If `i = 0`, then one of the places is 1. If `i ≥ 1`, then by (5) and (7) the probability is at most `e^{-((√q-1)²+2ε)t}` for some `ε > 0` and large `t`. And `P(X_t = 1) = e^{-((√q-1)²+o(1))t}` by (6). So

`P(dependent) = P(at least one walker is at 1)·(1 + O(e^{-εt}))`.

If `p = P(X_t = 1)`, the probability on the right is `1 - (1-p)^j = jp(1 + O(p))`. If the places are not a free basis, they are dependent; if one of them is 1, they are not a free basis. So the statement holds for "not a free basis", too. Two walkers are at 1 with probability at most `j²p²`. ∎

## 6. Theorem 3

Now `j = R` and `k = R - 1`, in steps. Let `ρ_i = μ_i/2R`. By Theorem 1 the rate is the largest of the numbers `ρ_i^{i+1}`, `0 ≤ i ≤ R - 1`. Here `ρ_0 = √q/R`, and with `u = 2R - 3 = q - 2` (for `R ≥ 3`)

`ρ_{R-1} = 1 - (q-u)(u-1)/(2Ru) = 1 - x` with `x = (1/R)(1 - 1/(2R-3))`, so `ρ_{R-1}^R = M_R`.

**(8)** `M_R > 1/e` *for `R ≥ 3`, and `M_R → 1/e`.* *Proof.* `-log(1-x) ≤ x + x²/(2(1-x))`. We have `Rx = 1 - 1/(2R-3)`, and `Rx² < 1/R`, and `1 - x > 1 - 1/R`. So `-R·log(1-x) < 1 - 1/(2R-3) + 1/(2(R-1)) < 1`. The limit is clear. ∎

**`R ≥ 15`.** We show that `ρ_i^{i+1} < 1/e` for `0 ≤ i ≤ R - 2`. *For `i = 0`:* `√(2R-1)/R < 1/e` means `R² - 2e²R + e² > 0`, and this holds for `R > e² + e√(e²-1) = 14.26`. *For `i ≥ 1` with `w_i = √q`:* `ρ_i^{i+1} = ρ_0^{i+1} < 1/e`. *For `i ≥ 1` with `u = 2i - 1 > √q`:* now `u ≤ q - 4`, and `ρ_i^{i+1} ≤ exp(-(i+1)(1-ρ_i)) = exp(-f(u)/(q+1))` with `f` from (7). As in (7) the minimum of `f` on `[√q, q-4]` is at an end. For `q ≥ 29` we have `f(√q) = (√q-1)²(√q+3)/2 > q + 1` (because `(√q-1)² > (q+1)/2` and `√q + 3 > 4`), and `f(q-4) = 2(q-1)(q-5)/(q-4) > q + 1`. So `ρ_i^{i+1} < 1/e`.

So by (8) the largest number is `M_R`, and only for `i = R - 1`. By (2) and (5) the following has exponentially smaller probability than `M_R^n`: there are an `i ≤ R - 2` and at least `i + 1` walkers that are heavy in a subgroup of rank `i`. If some `R - 1` of the places are dependent, then this happens, by (2) with `j = R - 1` and `k = R - 2`. So, given that the places are dependent, any `R - 1` of them are independent with probability tending to 1; and then they all lie in a subgroup of rank `R - 1`, by the definition of dependent.

**`R ≤ 14`.** A direct calculation of the numbers shows `ρ_i^{i+1} < ρ_0` for `1 ≤ i ≤ R - 1`. The closest case is `R = 14`, `i = 13`: `0.36991 < 0.37115`. So for even `n` the largest number is `ρ_0 = √(2R-1)/R`, only for `i = 0`, and we conclude as in Section 5. ∎

(For odd `n` no walker can be at 1. Then the largest number is `ρ_1²` for `R ≤ 4`, two walkers in a common cyclic group, and `M_R` for `R ≥ 5`. For `5 ≤ R ≤ 14` this is a calculation, too.)

---
rg: 2
id: extensions-split-just-short-of-a-first-moment-proof
kind: route
title: "Lift along nested partitions with few cuts; and cut the sum along a short word off at the length of the word"
target: extensions-split-just-short-of-a-first-moment
requires:
  - integral-test-for-random-primitives
---

The notation is that of the claim. Let `S_E` be a finite generating set of `E`, and `S` its image in `Γ`; both contain the inverses. Lengths in `Γ` are for `S`.

## Part 1

**Random partitions of `Γ`.** For `γ, γ'` in `Γ` let `dist(γ, γ') = |γ'γ^-1|`, so `γ` and `sγ` are neighbours. *There is a `C` such that for each `r >= 4` there is a random partition of `Γ` into pieces of diameter at most `Cr` that separates `γ` and `sγ` with probability at most `C/r`, for all `γ` in `Γ` and `s` in `S`.*

*Proof.* Let `n` be the Assouad-Nagata dimension. There is a `c` such that for each `r` the group is covered by `n + 1` families `F_0, ..., F_n` of sets of diameter at most `cr`, where two different sets of one family have distance at least `r`. Choose a whole number `u` with `0 <= u < r/3` at random, uniformly. Put `γ` into the piece that belongs to the first `i` for which some set `A` in `F_i` has distance at most `u` from `γ`, and to this `A`. There is only one such `A` in `F_i`, since `2u < r`; and there is such an `i`, since the sets cover `Γ`. The diameter is at most `cr + 2r/3`. Let `d_i(γ)` be the distance from `γ` to the union of `F_i`. If for each `i` both or none of `d_i(γ)`, `d_i(sγ)` are at most `u`, then `γ` and `sγ` have the same `i`, and the same `A`, because two different ones would have distance at most `2u + 1 < r`. As `|d_i(γ) - d_i(sγ)| <= 1`, for each `i` at most one value of `u` is bad. There are at least `r/3` values. So the probability is at most `3(n+1)/r`. ∎

**Partitions of `X`.** For `y = γx` let `dist(x, y) = |γ|`; the action is free. *For each `n >= 1` there is a measurable partition `Q_n` of `X` such that each piece lies in one orbit and has diameter at most `C2^n`, and such that the set of `x` for which `x` and `sx` lie in different pieces for some `s` in `S` has measure at most `C2^(-n)`.* (`C` may change from line to line.)

*Proof.* As `Γ` is amenable, the orbit relation is, up to a set of measure 0, the union of an increasing sequence of measurable equivalence relations with finite classes (Ornstein and Weiss). So one of them, `R`, separates `x` from some `sx` only on a set of measure at most `2^(-n)`. Choose a point `x_0` in each class of `R`, measurably. Each `x` in the class is `γ_x x_0` for one `γ_x`, and `dist(x, y) = dist(γ_x, γ_y)`. Divide each class by a partition of `Γ` as above with `r = 2^n`, the same for all classes (for `n = 1` take the partition of `Γ` into points): `x` and `y` are in one piece if `γ_x` and `γ_y` are. For a random partition the mean of the measure of the points that are separated from some `sx` in the same class is at most `|S| C 2^(-n)`. So one partition is at least as good as the mean. ∎

**Nested partitions.** Let `P_n` be the common refinement of `Q_n, Q_(n+1), ...`. Each piece of `P_n` lies in a piece of `P_(n+1)` and has diameter at most `C2^n`, and

    μ{ x : x and sx lie in different pieces of P_n for some s in S }  <=  2C 2^(-n).        (1)

So for almost all `x` and every `γ` the points `x` and `γx` lie in one piece of `P_n` for all large `n`.

**Lifts.** Choose a root in each piece of `P_n`, measurably, and let `ρ_n(x)` be the root of the piece of `x`. For `y, y'` in one orbit let `a(y, y')` be an element of `E` of length `dist(y, y')` with `π(a(y, y')) y' = y`, chosen by a fixed rule. Let

    λ_1(x) = a(x, ρ_1(x)),      λ_(n+1)(x) = λ_n(x) a(ρ_n(x), ρ_(n+1)(x)).

Then `π(λ_n(x)) ρ_n(x) = x`. The points `ρ_n(x)` and `ρ_(n+1)(x)` lie in one piece of `P_(n+1)`, so `|λ_n(x)| <= C(2 + 4 + ... + 2^n) <= 2C 2^n`.

**The splitting.** For `γ` in `Γ` let `σ(γ, x) = λ_n(γx) λ_n(x)^-1`, where `n` is so large that `x` and `γx` lie in one piece of `P_n`. This does not depend on `n`: from `n` to `n + 1` both `λ_n(γx)` and `λ_n(x)` are multiplied from the right by the same element, since the roots `ρ_n(x)` and `ρ_n(γx)` are the same. `π(σ(γ, x))` carries `x` to the root and then to `γx`, so it is `γ`, as the action is free. The second equation is clear from the definition with one large `n` for all three terms.

**Its size.** Let `s` be in `S`, and `n` the first number for which `x` and `sx` lie in one piece of `P_n`. Then `|σ(s, x)| <= 4C 2^n`. By (1) this number is larger than `k` with probability at most `2C 2^(-k)`. So `μ{ |σ(s, .)| > 4C 2^k } <= 2C 2^(-k)` for all `k >= 1`, and this gives the tail `C'/t`. For a product `γ = s_1 ... s_q` the length of `σ(γ, x)` is at most the sum of `q` such lengths at shifted points, and one of them is larger than `t/q` if the sum is larger than `t`. ∎

## Part 2

**From `σ` to `B`.** Let `B(g, x)` be the integer with `g = σ(π(g), x) e^(B(g, x))`. As `e` is central, `B(gg', x) = B(g, g'x) + B(g', x)` and `B(e, x) = 1`. For `s` in `S_E` we have `L(B(s, x)) <= |e^(B(s, x))| <= 1 + |σ(π(s), x)|`. (`|e^k| = |e^-k|`, so the sign does not matter.) So it is enough to show:

*Let `B(g, .)`, `g` in `E`, be measurable real functions with `B(gg', x) = B(g, g'x) + B(g', x)` and `B(e, x) = 1` for almost all `x`. Then `L(B(s, .))` is not integrable for some `s` in `S_E`.*

**The function `β`.** For a whole number `ℓ >= |e|` let `β(ℓ)` be the largest `k` with `|e^k| <= ℓ`. It is finite, since a ball in `E` is finite and `e` has infinite order. From `|e^(k+k')| <= |e^k| + |e^k'|` we get `β(ℓ + ℓ') >= β(ℓ) + β(ℓ')`. So for `|e| <= j <= ℓ`

    β(ℓ)  >=  [ℓ/j] β(j)  >=  (ℓ/2j) β(j).                                                 (2)

As `e` is distorted, there are `k` with `|e^k|/k` as small as one likes; so `β(ℓ)/ℓ` is not bounded, and by (2) it tends to `∞`. If `|b| >= 1` and `L(b) = j`, then there is a `k >= |b|` with `|e^k| = j`, so `|b| <= β(j)` whenever `j >= |e|`. Let `L'(b) = max(L(b), |e|)`. Then `|b| <= β(L'(b))` for all real `b`, since `β(|e|) >= 1`.

**The sum along a short word.** Suppose that all `L(B(s, .))`, `s` in `S_E`, are integrable. Then so are the functions `L'(B(s, .))`. Let `ℓ >= |e|` and `m = β(ℓ)`. So `e^m` is a word `t_1 ... t_q` in `S_E` with `q <= ℓ`, and for almost all `x`

    m  =  B(e^m, x)  =  sum over i of b_i(x),      b_i(x) = B(t_i, t_(i+1) ... t_q x).

*Large terms are rare.* The probability that `L'(b_i) > ℓ` for some `i` is at most the sum over `s` in `S_E` of `ℓ μ{L'(B(s, .)) > ℓ}`, and this tends to 0 for `ℓ -> ∞`, because the functions are integrable.

*The other terms are small.* Let `b_i'` be `b_i` where `L'(b_i) <= ℓ`, and 0 elsewhere. For the function `h = B(s, .)` consider

    G_ℓ  =  (ℓ/β(ℓ)) |h|   where L'(h) <= ℓ,   and 0 elsewhere.

There `|h| <= β(L'(h)) <= (2 L'(h)/ℓ) β(ℓ)` by (2), so `G_ℓ <= 2L'(h)`, which is integrable. At each point `G_ℓ <= |h| ℓ/β(ℓ) -> 0`. By dominated convergence `∫ G_ℓ dμ -> 0`. So the mean of `|b_1'| + ... + |b_q'|` is at most `ℓ` times the sum over `s` of the means of `|B(s, .)|` where `L' <= ℓ`, and this is `β(ℓ) o(1) = o(m)`.

For large `ℓ`, on a set of measure at least 1/2 no term is large, so there `m` is the sum of the `b_i'`. Then the mean of `|b_1'| + ... + |b_q'|` is at least `m/2`. Contradiction. ∎

## Part 3

*If the integral is finite.* Let `s` be in `S`. For the splitting of part 1, `|σ(s, x)| <= 4C 2^n` on the set where `n` is the first number with `x` and `sx` in one piece of `P_n`, and for `n >= 2` this set has measure at most `4C 2^(-n)`. So `∫ ψ(|σ(s, .)|) dμ` is at most `ψ(8C)` plus the sum over `n >= 2` of `4C 2^(-n) ψ(4C 2^n)`, and this is at most a constant times the sum of `2^(-n) ψ(2^n)`, since `ψ(At) <= A^a ψ(t)` for `A >= 1`. And `2^(-n) ψ(2^n) <= 2 ∫ ψ(t) t^(-2) dt` over `2^n <= t <= 2^(n+1)`. For products use `ψ(t + t') <= ψ(2 max(t, t')) <= 2^a (ψ(t) + ψ(t'))`.

*If it is infinite.* In terms of `β` the hypothesis is

    β(ℓ)  >=  c (ℓ/j)^a β(j)      for ℓ_0 <= j <= ℓ,                                        (3)

where we may take `ℓ_0 >= |e|` and `c <= 1`.

Let `B` be as in part 2, and `λ_s(x) = max(L(B(s, x)), ℓ_0)`. So `|B(s, .)| <= β(λ_s)`. Let `ℓ >= ℓ_0` and `m = β(ℓ)`. As before `m` is the sum of at most `ℓ` terms `b_i`, so it is at most the sum of the `min(|b_i|, m)`: either one of these is `m`, or the minima change nothing. Integrate:

    β(ℓ)  <=  ℓ · sum over s in S_E of ∫ min( β(λ_s), β(ℓ) ) dμ  <=  ℓ β(ℓ) c^(-1) · sum over s of ∫ min( (λ_s/ℓ)^a, 1 ) dμ,

by (3). Let `h_s = λ_s^a` and `M = ℓ^a`. We have found `sum over s of ∫ min(h_s, M) dμ >= c M^(1 - 1/a)` for all `M = ℓ^a`, and so, with another constant, for all large `M`, since the left side does not decrease. In the words of `integral-test-for-random-primitives`: the functions `h_s` have weight at least `1 - 1/a`. Let `φ(t) = ψ(t^(1/a))`. It is nondecreasing, `φ(0) = 0`, and `φ(t)/t = ψ(u)/u^a` with `u = t^(1/a)` is nonincreasing. With `t = u^a`

    ∫ from 1 to ∞ of φ(t) t^(-1/a - 1) dt  =  a ∫ from 1 to ∞ of ψ(u) u^(-2) du  =  ∞.

By Theorem 1 of that page `∫ φ(h_s) dμ = ∫ ψ(λ_s) dμ = ∞` for some `s`. As `λ_s <= L(B(s, .)) + ℓ_0 <= |σ(π(s), .)| + 1 + ℓ_0` and `ψ(t + t') <= 2^a (ψ(t) + ψ(t'))`, `ψ(|σ(π(s), .)|)` is not integrable. ∎

*Which centres are evenly distorted?* If `c_1 |k|^(1/D) <= |e^k| <= c_2 |k|^(1/D)` for `k ≠ 0`, then `β(ℓ)` lies between two multiples of `ℓ^D` for large `ℓ`, and (3) holds with `a = D`. If `c_1 log |k| <= |e^k| <= c_2 log |k|` for large `k`, then `β(ℓ)` lies between `e^(ℓ/c_2) - 1` and `e^(ℓ/c_1)` for large `ℓ`. Let `q >= 2c_2/c_1` be a whole number. Then `β(qℓ) >= e^(2ℓ/c_1) - 1 >= q^a β(ℓ)` for large `ℓ`, with any given `a`. Repeat this `i` times, where `q^i <= ℓ/j < q^(i+1)`: this is (3) with `c = q^(-a)`.

## The corollary

*If the class does not have finite order, no splitting is integrable.* If `e` is distorted, this is part 2. If `e` is not distorted, there is a `C` with `|k| <= C|e^k|` for all `k`: as `|e^(k+k')| <= |e^k| + |e^k'|`, the limit of `|e^k|/k` exists and is the infimum, and it is not 0. So `|B(s, .)| <= C(1 + |σ(π(s), .)|)`. If the right sides were integrable for all `s`, the function `b(g) = ∫ B(g, x) dμ` would be defined on `E`. It would be a homomorphism to `R`, since `Γ` preserves `μ`, with `b(e) = 1`. So the class would be 0 in `H^2(Γ; R)`, and then it has finite order, because `Γ` is finitely generated.

*If it has finite order, there is a bounded splitting.* The class is 0 in `H^2(Γ; Q)`, so there is a homomorphism `b: E -> Q` with `b(e) = 1`. Its image is `(1/n)Z` for some `n`. Let `X` be the set of the numbers `0, 1/n, ..., (n-1)/n` with the uniform measure. `E` acts on `X` by `x -> x + b(g)` modulo 1, and `e` acts trivially, so `Γ` acts. Let `B(g, x)` be the whole part of `x + b(g)`. Then `g'x = x + b(g') - B(g', x)`, so `B(g, g'x) + B(g', x) = B(gg', x)`, and `B(e, x) = 1`. So `σ(π(g), x) = g e^(-B(g, x))` is well defined, it is a splitting, and for each `γ` it has finitely many values. ∎ (The first half, for centres that are not distorted, was pointed out by a reader of this page.)

## Other kernels, and trees

Let `c` be a class of infinite order in `H^2(Γ; Z)` that has finite order after pulling it back to `E`. A multiple of `c` still has infinite order, and its pullback is 0. Call this multiple `c` again, and let `E_c -> Γ` be the central extension with kernel `Z` that belongs to it. That the pullback is 0 means that `E -> Γ` lifts to a homomorphism `f: E -> E_c`. It enlarges lengths by at most a constant factor. If `σ` is a splitting of `E`, then `f(σ(γ, x))` is one of `E_c` over the same action. If all `|σ(γ, .)|` were integrable, those of `f(σ)` would be too, against the first corollary. By the equation of a splitting it is enough to look at generators `γ = s`. ∎

*Trees.* Let `S` be a finite generating set of `Γ`, with one element from each pair `{s, s^-1}`, and let `Γ` act from the left on the Cayley graph with the edges `{g, gs}`. Let `E` be the free product of a copy of `Z` for each `s` in `S` with `s^2 ≠ 1` and a copy of `Z/2` for each `s` with `s^2 = 1`. (An edge `{g, gs}` with `s^2 = 1` can be turned around by the group, so it has no invariant direction; this is why the generator needs order 2 in `E`.) For a spanning tree `x` let `W(g, h; x)` in `E` be the word along the path from `g` to `h`. Then `W(g, h; x) W(h, k; x) = W(g, k; x)`, its image in `Γ` is `g^-1 h`, and `W(γg, γh; γx) = W(g, h; x)`. Let `σ(γ, x) = W(γ^-1, 1; x)`. Its image in `Γ` is `γ`, and

    σ(γγ', x)  =  W(γ'^-1 γ^-1, γ'^-1; x) W(γ'^-1, 1; x)  =  W(γ^-1, 1; γ'x) σ(γ', x)  =  σ(γ, γ'x) σ(γ', x).

So `σ` is a splitting of `E -> Γ` over the action of `Γ` on the spanning trees, with the law of the random tree as measure, and `|σ(γ, x)|` is the distance of `γ^-1` and `1` in the tree `x`. As `H^2(E; Z)` is a sum of groups of order 2, every class of `Γ` has finite order after pulling it back to `E`. ∎

Part 1 for this `E` gives words that fit together and have the tail `C/t`, if `Γ` is amenable of finite Assouad-Nagata dimension. We do not claim that they can be chosen as the paths of a tree.

## The example

`A` in `SL(2, Z)` lifts to an automorphism of the Heisenberg group `H` that fixes the centre, because it multiplies the commutator form by its determinant 1. Let `E = H ⋊ Z`, and let `e` generate the centre of `H`. In `Z^2 ⋊ Z` each vector `v` in `Z^2` has length at most `C log(2 + |v|)`, since `A` is hyperbolic. So for each `v` there is an element of `H` over `v` of this length. The commutator of two such elements over `(n, 0)` and `(0, n)` is `e^(±n^2)`. For `k >= 1` let `n` be the whole part of the root of `k`; then `k = n^2 + r` with `0 <= r <= 2n`, so `|e^k| <= C log(2 + k) + |e^r|`, and `|e^k| <= C' log(2 + k)` follows by repeating this. On the other hand a word of length `q` in `E` that lies in `H` is a product of at most `q` elements `A^i(h)`, where `|i| <= q` and `h` is a generator of `H` or its inverse. So its coordinates in `H` are at most `C^q`, and `|e^k| >= c log k` for large `k`. So `L(b)` is like `log(2 + |b|)`. The group `Z^2 ⋊ Z` is polycyclic, so part 1 applies. ∎

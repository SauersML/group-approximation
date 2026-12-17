---
rg: 2
id: prices-of-orbit-equivalence-with-odometers-proof
kind: route
title: "Independent blocks, and blocks with two scales whose cells are graphs of polynomials"
target: prices-of-orbit-equivalence-with-odometers
requires: [odometer-price-is-decided-by-names]
---

The class `Φ`, the distance `d_φ`, φ-LK and Theorem A are those of `odometer-price-is-decided-by-names` and its proof.

By Theorem A everything about "φ-integrably orbit equivalent (φ-OE) to an odometer" is a question about words. The answer is the same for all odometers.

**Theorem B.**

1. *(Bernoulli shifts.)* Let `φ ∈ Φ`, let `S` be an odometer and `B` a Bernoulli shift of any entropy in `(0, ∞]`. Then `B` and `S` are φ-OE if and only if `liminf φ(t)/log t = 0`.
2. *(No rate.)* For every unbounded `φ ∈ Φ` there is an ergodic `T` of entropy 0 that is not φ-OE to any odometer.
3. *(Every exponent.)* For every `p ∈ (0,1)` there is an ergodic `T` of entropy 0 that is `t^s`-OE to all odometers for all `s < p`, and to no odometer for any `s > p`.
4. *(Kakutani equivalence is never implied.)* For every sublinear `φ` there is an ergodic `T` of entropy 0 that is φ-OE to all odometers and is not loosely Bernoulli. So `T` is not Kakutani equivalent to any of them.

Part 4 answers Question 1.2 of C. Correia, arXiv:2504.02021, with "no" for every sublinear `φ`; there `T` was known with `t^s` for all `s < 1/2`. Part 1 sharpens Theorem B there (some `T` of given positive entropy, `φ = log t/log^(∘m) t`, some odometers). Part 2 is `no-quantitative-dye-theorem`, now with one `T` for all odometers.

Define the *exponent* `p*(T) ∈ [0,1]` as the supremum of all `s < 1` such that `T` is `t^s`-OE to an odometer (0 if there is none). Rank one: `p* = 1`. Positive entropy: `p* = 0`. By 3 all values occur in entropy 0 (0 by part 2 with `φ = log(1+t)`; 1 for rank one).

**Theorem C (two arbitrary transformations).** *If the ergodic transformations `T` and `R` are `t^a`-OE, `0 < a < 1`, then `p*(T) >= (a/2) p*(R)` and `p*(R) >= (a/2) p*(T)`.* So two transformations with `p*(T) < p*(R)` are not `t^a`-OE for any `a > 2p*(T)/p*(R)`. And `p* > 0` is invariant under orbit equivalence with any power.

## 1. Bernoulli shifts

If `liminf φ(t)/log t > 0`, then `log(1+t) <= Aφ(t) + A`, and a φ-LK transformation has entropy 0 (`odometer-price-is-decided-by-names-proof`, Section 3).

Let `liminf φ(t)/log t = 0`. Let `B` be the shift on `Y^Z` with the product measure, `c` a finite partition and `ε > 0`. There are `k` and a finite partition `π` of `Y` such that `c` agrees, up to measure `ε`, with a function `c'` of the letters `π(y_(-k)), ..., π(y_k)`. If `θ` is a bijection of `[0,n)` with `cost(θ)` and share of wrong letters below `ε'` for the `π`-names, then for the `c'`-names the share of wrong letters is at most `(3k+1)ε' + 2k/n`. So it is enough to find centres for the `π`-names. Let `h` be the entropy of `π`, `b = h + 1`.

Cut `[0,n)`, `n = LM`, into `M` blocks of length `L`. The names of the blocks are independent, with the same law `ν`. Let `δ < 1/3`. For large `L` there is a set `G` of at most `e^((h+δ)L)` names with `ν(G) >= 1 - δ`. Let `M` be about `e^((h+2δ)L)`. The mean distance between the empirical law of the `M` names and `ν` is

    E sum over a of |emp(a) - ν(a)|  <=  sum over a ∈ G of (ν(a)/M)^(1/2) + 2δ  <=  (|G|/M)^(1/2) + 2δ  <=  3δ.

So there is one `x_0` such that for all `x` outside a set of measure `6δ^(1/2)` the blocks of `x` and of `x_0` can be paired such that all but `6δ^(1/2) M` pairs have the same name. This pairing is a bijection with at most `M` breaks on each side and jumps at most `n`. So its cost is at most `2(1+φ(n))/L`, where `n <= e^(bL)` for large `L`. If `φ(t_r)/log t_r -> 0`, `t_r -> ∞`, take `L = ⌊(log t_r)/b⌋`: the cost tends to 0. So `B` is φ-LK. ∎

## 2. A family with two scales

Let `q_i = 2^(i+5)`, `i >= 1`, and let `F_q` be the field with `q` elements. `T` is built by cutting and stacking without spacers. At stage `i` there are `m_i = q_i²` towers of the same height `H_i` and the same width, the *types*, numbered by the pairs `(a,b) ∈ F_(q_i)²`; `H_1 = 1`. A *block of level `i`* is a run through a tower of stage `i`; `ℓ_i(x)` is the type of the block that contains `x`.

*Step from `i` to `j = i+1`.* Write `q = q_i`. There are `q^4` polynomials `f` over `F_q` of degree at most 4 with `f(0) = 0`. Since `m_j = 4q² <= q^4`, we can number the types of stage `j` by different such `f`. For integers `r, K, N` the new tower of type `f` consists of columns of the old towers in the order

    B_f = ( product over t ∈ F_q of ( product over s ∈ F_q of (s, f(s)+t)^r )^K )^N.

It contains each old type `NKr` times. Put `R = rH_i` (*letter runs*), `P = qR`, and `R' = KP` (*cell runs*: here only the types on the graph of `f + t` occur, periodically with period `P`, each for `1/q` of the time). So `B_f` has the period `qR'`, and `H_j = N q R'`. We write `R_j, P_j, R'_j`, and always choose `N` so large that `H_j >= 4^j q R'_j`.

The graphs of `f + t` and `f' + t'` for `f != f'` have at most 4 common points, since `f - f'` is not constant.

`T` is ergodic and has entropy 0: every block of level `j > i` meets a given level of stage `i` equally often, and a piece of an orbit of length `H_j` has at most `H_j m_j²` names with respect to stage `i`, `log m_j = o(H_j)`.

**Proposition 1 (upper bound).** *Let `φ ∈ Φ`. Suppose that there are multiples `ρ_j` of `R_j`, with `K_j R_j/ρ_j` an integer, such that for infinitely many `j`, as `j -> ∞`,*

    (1 + φ(2q²ρ_j))/R_j  +  (1 + φ(2qR'_j))/ρ_j  ->  0        (q = q_(j-1)).

*Then `T` is φ-LK.*

*Proof.* Let `w_j` be the word `(product over all (a,b) ∈ F_q² of (a,b)^(ρ_j/H_i))^(...)` of length `H_j`. Its period is `q²ρ`, and a period `qR'` of `B_f` has the length of `KR/ρ` periods of `w_j`. We map each period of `B_f` to the same place. In it, for each `t`, divide the cell run of `t` into `KR/ρ` segments of length `qρ`; each contains `ρ/R` letter runs of each of its `q` types. Send the letter runs of the `g`-th segment of every `t` to the `g`-th period of `w_j`: the `e`-th run of type `(a,b)` there to the `e`-th piece of length `R` of `(a,b)^(ρ/H_i)`. This is a bijection that preserves the types of level `i`. *Breaks on the side of `B_f`:* at the ends of letter runs, jumps at most `2q²ρ`; at the ends of cell runs, jumps at most `2qR'`. *On the side of `w_j`:* inside `(a,b)^(ρ/H_i)` after each piece of length `R`, jumps at most `qR`; at the ends of these runs of length `ρ`, jumps at most `2qR'`. Since `ρ <= R'`, the cost is at most twice the number in the proposition.

So all types of level `j` have one centre `w_j`, the same for all `f`. Now let `c` be a finite partition and `ε > 0`. For some `i_0`, `c` agrees up to `ε` with a function of the level of `x` in the towers of stage `i_0`, so for `j > i_0` with a function of `ℓ_(j-1)(x)` and of the height of `x` in its block of level `j-1`. The names of a long piece `[0,n)` are, up to the two ends, a sequence of blocks of level `j`. Send them in order to the places of `w_j^∞`. This costs in addition at most `2(1+φ(2H_j))/H_j` between the blocks and `O(H_j + 1 + φ(n))/n` at the ends. So for large `j` and then large `n` the word `w_j^∞` is a centre. ∎

**Proposition 2 (lower bound).** *Let `φ ∈ Φ`. Suppose that there are integers `u_j` such that for all large `j`*

    φ(u_j) >= 2^j P_j      and      φ(2^(-j) R'_j) >= 2^j u_j.

*Then `T` is not φ-LK.*

*Proof.* Let `C = max(1, φ(1))`, so `φ(u) <= Cu` for `u >= 1`. Let `ε = 1/16`, let `i_0` be large, `c = ℓ_(i_0)`. Let `J > i_0` be large and `n = ⌈2^(-J) H_J⌉`. We show that no word `w` is a centre for this `n`. If `w` is one, there are two points `x, x'` with `d_φ(c_n(x), w) < ε`, `d_φ(c_n(x'), w) < ε` such that `x, ..., T^(n-1)x` lie in one block of level `J`, those of `x'` too, and the types of the two blocks are different. (The exceptions have probability at most `2ε + 2(2^(-J) + 1/H_J) + 1/m_J` for independent `x, x'`.) Let `θ, θ'` be the best bijections to `w`. For `k ∈ [0,n)` and `i_0 <= i <= J` let `a_i(k) = ℓ_i(T^(θ^(-1)(k)) x)` and `a'_i(k) = ℓ_i(T^(θ'^(-1)(k)) x')`: the types that sit at place `k` of `w`. Let `g_i` be the share of all `k` with `a_i(k) = a'_i(k)`. Then `g_J = 0`, and `g_(i_0) >= 1 - 2ε`, since at most places both are equal to `w_k`. We show

    g_i  <=  g_j + 4/q_i + 40C · 2^(-j),      j = i + 1,  i_0 <= i < J.                         (6)

The sum over `i` is less than `1/4` if `i_0` is large. This is the contradiction.

*Proof of (6).* Write `u = u_j` and so on. Cut `[0,n)` into intervals `U` of length `u` (the first and the last may be shorter), with a random offset.

*(A) Few `U` are long in `x`.* Let `D = 2^(-j) R'`. Going through `U` step by step, we see that the diameter `D_U` of `θ^(-1)(U)` satisfies `φ(D_U) <= φ(u) +` the sum of `φ(jump)` over the breaks of `θ^(-1)` in `U`. So the `U` with `D_U > D` cover at most the share `(φ(u) + εu)/φ(D) <= 2C · 2^(-j)` of `[0,n)`. (The shorter intervals at the ends are included.)

*(B) Most of the others lie in one cell run.* If `D_U <= D`, but `θ^(-1)(U)` is not contained in one cell run of level `j` of `x`, then it is contained in the set of the points that have distance at most `D` from an end of a cell run. These are at most `2D(n/R' + 3) <= 8 · 2^(-j) n` points, since `n >= R'`.

*(C) Few points leave `U` soon.* Call `i ∈ [0,n)` *leaky* if for some `0 <= a < P` we have `i + a >= n`, or `θ(i+a)` is not in the interval `U` of `θ(i)`. For a random offset, a break with jump `d` leads out of its `U` with probability at most `min(1, d/u) <= φ(d)/φ(u)`, any other step with probability `1/u <= C/φ(u)`. So the mean number of leaky points is at most `P(Cn + εn)/φ(u) + P <= 3C · 2^(-j) n`.

(A) and (B) hold for every offset, and in the same way for `x'`. Choose the offset such that the number of leaky points of `x` is at most `3C · 2^(-j) n`; those of `x'` are not needed. Let `U` be good in the sense of (A) and (B) for `x` and `x'`. So `θ^(-1)(U)` lies in one cell run of `x`, of type `f` and with the number `t`, and `θ'^(-1)(U)` in one of `x'`, with `f'` and `t'`. If `f = f'`, then `a_j = a'_j` on all of `U`. Let `f != f'`. If `a_i(k) = a'_i(k)`, `k ∈ U`, then this type is one of the at most 4 common points of the graphs of `f + t` and `f' + t'`. Each single type `l` satisfies

    #{ k ∈ U : a_i(k) = l }  <=  |U|/q + #(leaky points in θ^(-1)(U)).

Indeed, let `O = θ^(-1)(U)`. For `0 <= a < P` the number of `y ∈ O` with type `l` is at most the number of `y ∈ O` such that `y + a ∈ O` has type `l`, plus the number of `y ∈ O` with `y + a` not in `O`. Take the mean over `a`. A point that is not leaky sees one full period of a cell run and contributes at most `1/q`, a leaky one at most 1. Summing over the 4 types and all `U` we get `g_i <= g_j + 4/q + 12C · 2^(-j) + 2(2C + 8) 2^(-j)`. ∎

**Proof of Theorem B, 2.** Let `φ ∈ Φ` be unbounded. When `P_j = q r H_i` is chosen, choose `u_j` with `φ(u_j) >= 2^j P_j`, then `K_j` with `φ(2^(-j) R'_j) >= 2^j u_j`. ∎

**Proof of Theorem B, 3.** Choose `R_j` so large that `4^j q_j^4 <= R_j^(1/j)`. Let `ρ_j = R_j ⌊R_j^(1/p - 1)⌋` and `K_j = (ρ_j/R_j) ⌊R_j^(1/p² - 1/p)⌋`, so `R'_j` is `q R_j^(1/p²)` up to a factor of at most 4. For `s < p` Proposition 1 applies to `φ(t) = t^s`: up to factors `R_j^(O(1/j))` the two terms are `R_j^(s/p - 1)` and `R_j^(s/p² - 1/p)`. For `s > p` let `u_j` be the smallest integer with `u_j^s >= 2^j P_j`. It is `R_j^(1/s + O(1/j))`. Since `s/p² > 1/s`, Proposition 2 applies if `s < 1`. A `t^s`-integrable cocycle with `s >= 1` is `t^(s')`-integrable for all `s' < 1`, so the case `s >= 1` follows. ∎

So for this family the exact condition is that `R'` is smaller or larger than `φ^(-1)(φ^(-1)(R))`: a common centre may lie in the middle, at the scale `φ^(-1)(R)`.

## 3. Not loosely Bernoulli

Let `φ` be sublinear, that is `φ(t)/t -> 0`. Cocycles are integers, so only the values `φ(0), φ(1), ...` matter. For each `ε` there is a `C` with `φ(t) <= C + εt` for them. So the smallest concave nondecreasing function above them is sublinear too. Subtract its value at 0, which does not change integrability. So we may assume `φ ∈ Φ`. In the family take `K_j = 8^j`, and choose `R_j` so large (depending on `q` and `K_j`) that `(2 + 2φ(2q²K_j R_j))/R_j <= 2^(-j)`. With `ρ_j = R_j` Proposition 1 shows that `T` is φ-LK. By Theorem A it is φ-OE to every odometer.

*`T` is not loosely Bernoulli.* For entropy 0, loosely Bernoulli means: for each `c` and `ε`, for all large `n`, most pairs `x, x'` have an order preserving partial matching of `c_n(x)` with `c_n(x')` that matches equal letters and leaves at most `εn` letters unmatched on each side (Katok, Feldman, Ornstein-Rudolph-Weiss). Let `ε = 1/16`, `c = ℓ_(i_0)`, `J`, `n = ⌈2^(-J)H_J⌉`, `x, x'` be as above, and suppose that there is such a matching. For a matched pair `(y, y')` let `a_i = ℓ_i(T^y x)`, `a'_i = ℓ_i(T^(y') x')`, and let `g_i` be `1/n` times the number of pairs with `a_i = a'_i`. Again `g_J = 0`, `g_(i_0) >= 1 - ε`. We show `g_i <= g_j + 4/q_i + 40 · 2^(-j)`.

Let `u = 2^j P`, `D = 2^j u`, so `D <= 2^(-j) R'`. Cut the side of `x'` into intervals `U` of length `u`. The partners of `U` lie in an interval `O_U` of the side of `x`; these intervals are disjoint. So at most `n/D` of them are longer than `D`, and their `U` contain at most `un/D = 2^(-j) n` points. If `O_U` is not longer than `D`, but not in one cell run, then all partners in it have distance at most `D` from an end of a cell run: at most `8 · 2^(-j) n` points. The `U` that are not in one cell run of `x'` have at most `u(n/R' + 3) <= 4 · 2^(-j) n` points. For every other `U` with different types `f != f'` of level `j`, the pairs with `a_i = a'_i` have one of at most 4 types, and each type occurs in `O_U` at most `|O_U|/q + R` times. The sum over all `U` is at most `4n/q + 4R(n/u + 2) <= 4n/q + 12 · 2^(-j) n`. ∎

Loosely Bernoulli is invariant under Kakutani equivalence, and odometers are loosely Bernoulli (Ornstein-Rudolph-Weiss). This gives the last sentence of part 4.

## 4. Two arbitrary transformations (Theorem C)

We take `T`, `R` and an odometer `S` on one space with the same orbits. Let `b < p*(R)`. By Theorem A `S` can be chosen such that `Rx = S^(α_2(x)) x`, `Sx = R^(β_2(x)) x` and `|α_2|^b, |β_2|^b` are integrable. Also `Tx = R^(α(x)) x`, `Rx = T^(β(x)) x`, where `|α|^a, |β|^a` are integrable. Then `Tx = S^(A(x)) x` with `|A(x)| <= sum of |α_2(R^i x)|` over the `|α(x)|` steps between `x` and `Tx`. Let `M(x)` be the supremum over `N >= 1` of `(1/N) sum over |i| <= N of |α_2(R^i x)|^b`. By the maximal ergodic theorem `μ(M > t) = O(1/t)`, so `M^e` is integrable for each `e < 1`. For `0 < s < b <= 1`

    |A|^s  <=  ( sum of |α_2(R^i x)|^b )^(s/b)  <=  ( M |α| )^(s/b).

By Hölder's inequality with `1/P + 1/Q = 1` this is integrable if `Ps/b < 1` and `Qs/b <= a`. Such `P, Q` exist if `s/b + s/(ab) < 1`, that is `s < ab/(1+a)`. In the same way `Sx = T^(A'(x)) x` with `|A'|^s` integrable for `s < ab/(1+b)`. So `T` is `t^s`-OE to `S` for all `s < ab/2`. ∎

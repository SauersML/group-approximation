---
rg: 2
id: one-list-of-steps-leads-through-every-group-proof
kind: route
title: "At a suitable time a lazy random walk is nearly invariant under c n/log N steps and has not left the ball of radius 24n; log N such pieces, or one piece in a larger ball, reach every place of B(n), and only finitely many maps have to be served"
target: one-list-of-steps-leads-through-every-group
requires: []
---

Logarithms are natural. Let `G` be a nontrivial group with generators `s_1, ..., s_d`, `|g|` the word length, `B(n)` the ball of radius `n` around 1, and `β(n) = |B(n)|`. The route of a word `w = w_1w_2...` is `1, w_1, w_1w_2, ...`.

Fix `n ≥ 1` and let `N = β(n) ≥ 2`, `ℓ = log N`. We may assume that `B(n-1) ≠ B(n)`: otherwise `G` is finite, and we replace `n` by the smallest `n'` with `B(n') = B(n)`. Then `N ≥ n+1`. Let `a = ℓ/n`.

A *lazy letter* is empty with probability `½` and each one of the `2d` letters `s_i^{±1}` with probability `1/(4d)`. Let `p_t(g)` be the probability that the product of `t` independent lazy letters is `g`. For functions on `G` let `(Pf)(g) = ½f(g) + Σ_s f(gs)/(4d)`, where `s` runs through the `2d` letters. `P` is self-adjoint on `ℓ²(G)`, and `0 ≤ P ≤ 1`, because the walk is lazy. We have

(1)   `⟨(1-P)f, f⟩ = ½ Σ_g Σ_s (1/(4d))·|f(g) - f(gs)|²`.

**Proposition.** There is a number `C_1`, which depends only on `d`, such that for all `1 ≤ n < N` there is a random word `U = U(n,N)` of length at most `C_1N^{C_1}` with the following property. If `G` is a group with `d` generators, `β(n) = N` and `B(n-1) ≠ B(n)`, then for every `x ∈ B(n)`, with probability at least `exp(-C_1ℓ²)`, the route of `U` ends at `x` and stays in `B(25n)`.

The point is that the distribution of `U` depends only on `n` and `N`, not on the group.

## 1. Fast growth

Let `κ = 1/(9√d)`. If `a ≥ κ`, let `U` consist of `n` lazy letters. Each `x ∈ B(n)` is a product of `n` letters, some of them empty. So the probability to end at `x` is at least `(4d)^{-n} ≥ N^{-log(4d)/κ}`, and the route stays in `B(n)`. Since `ℓ ≥ log 2`, this is at least `exp(-C_1ℓ²)`.

From now on let `a < κ ≤ 1/9`. Then `N ≥ 8`: if `N ≤ 7`, then `n ≤ 6` and `a ≥ (log 2)/6 > 1/9`.

## 2. The walk returns often enough

Let `P_B` be the walk that is killed outside of `B = B(n)`, that is `P_B = 1_BP1_B`, and let `λ` be its largest eigenvalue. *Claim:* `λ ≥ 1 - 4a²`.

Let `f(g) = e^{-a|g|} - e^{-an}` for `g ∈ B` and `f = 0` elsewhere, and `Z = Σ_{g∈B} e^{-2a|g|} ≥ 1`. Note that `e^{-an} = 1/N`. We have `f(g) ≥ ½e^{-a|g|}` unless `e^{-a|g|} < 2/N`, and the places with `e^{-a|g|} < 2/N` contribute at most `N·4/N² ≤ ½ ≤ Z/2` to `Z`. So `‖f‖² ≥ Z/8`. If `g` and `gs` are neighbours and `i` is the smaller one of their lengths, then `|f(g)-f(gs)| ≤ a·e^{-ai}`; this is also true if one of them is outside of `B`, because then both values are 0. In (1) each place is the one with the smaller length for at most `4d` ordered pairs (for pairs with equal lengths the difference is 0). So `⟨(1-P)f,f⟩ ≤ ½·(1/(4d))·4d·a²Z = ½a²Z ≤ 4a²‖f‖²`. This proves the claim.

Now `λ^{2t} ≤ tr(P_B^{2t}) ≤ Σ_{g∈B} p_{2t}(1)`, so

(2)   `p_{2t}(1) ≥ λ^{2t}/N ≥ (1-4a²)^{2t}/N` for all `t ≥ 0`.

## 3. A time at which the walk is nearly invariant

Let `T = ⌈n/a⌉ = ⌈n²/ℓ⌉` and `r_t = p_{2t+2}(1)/p_{2t}(1) ≤ 1`. Since `p_{2t}(1) = ‖P^tδ_1‖²`, the inequality of Cauchy and Schwarz gives `r_t ≤ r_{t+1}`. So `r_{T-1}^T ≥ r_0r_1...r_{T-1} = p_{2T}(1)`, and by (2)

`r_{T-1} ≥ (1-4a²)²·N^{-1/T} ≥ (1-8a²)(1-a²) ≥ 1 - 9a²`,

because `ℓ/T ≤ ℓ²/n² = a²`. Let `q = P^{T-1}δ_1`, so `q(g) = p_{T-1}(g)`, `q(g) = q(g^{-1})`, and `‖Pq‖² = r_{T-1}‖q‖²`.

*It is nearly invariant.* As `P² ≤ P`, we have `⟨(1-P)q,q⟩ ≤ ‖q‖² - ‖Pq‖² ≤ 9a²‖q‖²`. For `z ∈ G` let `(R_zq)(g) = q(gz)`; this is a unitary operator. By (1), `‖q - R_sq‖² ≤ 8d·9a²‖q‖²`, so `‖q - R_sq‖ ≤ 9√d·a‖q‖` for each letter `s`. Hence `‖q - R_zq‖ ≤ 9√d·a·|z|·‖q‖`. Let `k = ⌊1/(9√d·a)⌋`. Since `a < κ`, we have `k ≥ 1`. For `|z| ≤ k` we get `‖q - R_zq‖ ≤ ‖q‖`, so `⟨q,R_zq⟩ ≥ ½‖q‖²`, that is

(3)   `p_{2T-2}(z) ≥ ½·p_{2T-2}(1)` for all `z` with `|z| ≤ k`.

*It is not too small.* By (2), `p_{2T-2}(1) ≥ p_{2T}(1) ≥ (1-4a²)^{2T}/N`. As `4a² ≤ ½`, we have `1-4a² ≥ e^{-8a²}`, and `a²T ≤ a²(n/a+1) = ℓ + a² ≤ 2ℓ`. So `p_{2T-2}(1) ≥ e^{-32ℓ}/N = N^{-33}`.

## 4. It does not go far

By the bound of Carne and Varopoulos, `p_t(g) ≤ 2e^{-|g|²/(2t)}`. A walk of `2T-2` steps that leaves `B(24n)` is at some time `t ≤ 2T` at a place of length exactly `24n`, and there are at most `β(24n) ≤ N^{24}` such places. So the probability of this is at most

`2T·N^{24}·2·exp(-24²n²/(4T)) ≤ 4T·N^{24}·N^{-72} ≤ 8N^{-46} ≤ ¼N^{-33}`,

because `T ≤ n/a + 1 ≤ 2n/a`, so `n²/(4T) ≥ na/8 = ℓ/8` and `T ≤ 2n²/ℓ ≤ 2N²`, and because `N ≥ 8`. With (3) we get

(4)   for every `z` with `|z| ≤ k`, a walk of `2T-2` lazy letters ends at `z` and stays in `B(24n)` with probability at least `¼N^{-33} ≥ N^{-34}`.

Here `k = ⌊n/(9√d·ℓ)⌋`, and the only assumptions were `B(n-1) ≠ B(n)`, `β(n) = N` and `a = ℓ/n < κ`.

## 5. Many short pieces

Let `m = ⌈n/k⌉`, and let `U` consist of `m(2T-2)` lazy letters. Let `x ∈ B(n)`. We write `x = z_1z_2...z_m` with `|z_i| ≤ k` along a shortest path, so that all products `z_1...z_i` are in `B(n)`. With probability at least `N^{-34m}` the `i`-th piece of `U`, of length `2T-2`, has the product `z_i` and stays in `B(24n)`, for all `i`. Then the route of `U` ends at `x` and stays in `B(25n)`. As `⌊y⌋ ≥ y/2` for `y ≥ 1`, we have `1/k ≤ 18√d·a`, so `m ≤ 18√d·ℓ + 1 ≤ 19√d·ℓ`, and `N^{-34m} ≥ exp(-646√d·ℓ²)`. The length of `U` is at most `2mT`, which is at most a power of `N`, up to a constant. The numbers `T`, `k`, `m` depend only on `n`, `N` and `d`. This proves the Proposition.

## 6. Finite lists

Let `1 ≤ n < N` and `ℓ = log N`. Whether the route of a word ends at `x` and stays in `B(25n)` depends only on the *map* of `B(25n)`: the places of this ball, the start, and for each place and each letter the place to which the letter leads, or the remark that it leads out of the ball. If `β(n) = N`, this map has at most `N^{25}` places. So there are at most `exp(C_2N^{26})` pairs of such a map and a place `x` in it, where `C_2` depends only on `d`. The same is true for `B(24n)`.

We use three kinds of finite lists of words.

- **`Λ(n,N)`.** Take `M` independent copies of `U(n,N)`. For a given pair the probability that none of them ends at `x` and stays in `B(25n)` is at most `(1-e^{-C_1ℓ²})^M ≤ exp(-M·e^{-C_1ℓ²})`, if `x ∈ B(n)` and the map comes from a group as in the Proposition. Let `M` be the smallest integer with `M > C_2N^{26}·e^{C_1ℓ²}` and `M ≥ N`. Then the sum of these probabilities over all these pairs is less than 1. So there is a fixed list `Λ(n,N)` of `M` words such that for every group `G` with `d` generators, `β(n) = N` and `B(n-1) ≠ B(n)`, every `x ∈ B(n)` is the end of the route of one of them.
- **`Λ'(n,N)`,** only if `ℓ/n < κ`. Do the same with single pieces, that is, with words of `2T-2` lazy letters. The sum is now over the pairs (map of `B(24n)`, `z`) that come from groups with `β(n) = N` and `B(n-1) ≠ B(n)`, and with `z ∈ B(n)`, `|z| ≤ k = ⌊n/(9√d·ℓ)⌋`. By (4) the probability is now at least `N^{-34}`, so it is enough to take the smallest number of copies that is larger than `C_2N^{60}` and at least `N`. We get a list such that for every `G` as before every `z ∈ B(n)` with `|z| ≤ n/(9√d·ℓ)` is the end of the route of one of its words.
- **`E(n)`.** All words of length at most `n`.

The *cost* of a list is the number of letters of all `uu^{-1}`, where `u` runs through the list and empty letters are also counted. `Λ(n,N)` and `Λ'(n,N)` have at least `N` words, so their cost is at least `N`. The cost of `E(n)` is at least `n`. Since `2T ≤ 4N²` in `Λ'`, we have

(5)   `cost Λ(n,N) ≤ exp(C_3ℓ²)`,   `cost Λ'(n,N) ≤ C_4N^{62}`,   `cost E(n) ≤ 2n(2d+1)^n`,

with `C_3, C_4` that depend only on `d`.

## 7. One list for all groups

Now define `w` in stages `j = 1, 2, 3, ...`. In stage `j` take all lists of the three kinds that have cost at most `2^j` and were not used before, ordered by their kind, then by `n`, then by `N`, and write `uu^{-1}` for each of their words `u`, without the empty letters. After each `uu^{-1}` the walker is at 1 again.

In a list `Λ(n,N)` or `Λ'(n,N)` of cost at most `2^j` we have `n < N ≤ 2^j`, and for `E(n)` we have `n ≤ 2^j`. So at most `2·4^j + 2^j ≤ 3·4^j` lists have been used when stage `j` is finished, and at most `3·8^j` steps have been made. A list of cost `c ≥ 1` is used at the latest in the first stage with `2^j ≥ c`, and then `2^j ≤ 2c`. So

(6)   a list of cost `c` is finished after at most `24c³` steps.

*Part 1.* Let `G` be not trivial, and let `N = β(n)`. If `B(n-1) = B(n)`, replace `n` by the smallest `n'` with `B(n') = B(n)`; this does not change `N`. Then `n < N`, and all places of `B(n)` have been visited when `Λ(n,N)` is finished. By (5) and (6) this is after at most `24·exp(3C_3ℓ²) ≤ exp(Cℓ²)` steps, since `ℓ ≥ log 2`. If `G` is trivial, nothing has to be done.

*Fast growth.* If `β(n) ≥ q^n` with `q > 1`, a power of `β(n)` is enough, because of `E(n)`: `24·(2n(2d+1)^n)³ ≤ e^{Cn} ≤ β(n)^{C/log q}`, with a number `C` that depends only on `d`.

## 8. One piece in a larger ball

*Part 2.* Let `R` be a radius with `B(R-1) ≠ B(R)` and `R > 9√d·n·log N`, where `N = β(R)`. Then `N ≥ R+1 ≥ 2`, `log N/R < 1/(9√d·n) ≤ κ`, and `n ≤ R`. So the list `Λ'(R,N)` exists, and since `n < R/(9√d·log N)`, every place of `B(n)` is the end of the route of one of its words. By (5) and (6) it is finished after at most `24·(C_4N^{62})³ = 24C_4³·β(R)^{186}` steps.

*The example.* Let `H ≥ 2` and `R = ⌈H·n·log(n+1)⌉`, and let `β(R) ≤ R^D`, `D ≥ 1`. We have `R ≤ 2H·n·log(n+1)`, so `log R ≤ log(2H) + 2·log(n+1)`. Hence `9√d·n·log β(R) ≤ 9√d·n·D·(log(2H)/log 2 + 2)·log(n+1) < R` as soon as `H > 9√d·D·(log(2H)/log 2 + 2)`. Choose such an `H`; it depends only on `d` and `D`. By part 2 the number of steps is at most `C·R^{186D} ≤ C·(2H)^{186D}·(n+1)^{372D} ≤ (n+1)^{C'}`. ∎

## 9. The list is computable

The decision whether `ℓ/n < κ`, and the numbers `T = ⌈n²/ℓ⌉` and `k = ⌊n/(9√d·ℓ)⌋`, can be computed: `ℓ = log N` is transcendental for `N ≥ 2`, so `ℓ/n = κ` is impossible, and `n²/ℓ` and `n/(9√d·ℓ)` are never integers; so approximations decide.

Call an *abstract map* any finite set of at most `N^{25}` places with a start, in which every letter leads from each place to a place or out of the set, such that `s` and `s^{-1}` undo each other. Take for `C_1`, `C_2` and the other constants explicit integers. For an abstract map and a place `x` in it one can compute the exact probability that the route of `U(n,N)` ends at `x` and never leaves the map. Let `𝓜` be the set of all pairs (abstract map, `x`) for which this probability is at least a fixed rational number a little below `exp(-C_1ℓ²)`. It is a finite set that can be computed, and by the Proposition it contains all pairs that come from groups and from `x ∈ B(n)`. The argument of section 6 works for all pairs in `𝓜`, with slightly larger constants. So there is a list `Λ(n,N)` that is good for all of them, and it is found by trying all lists of the given number of words one after the other. The same works for `Λ'(n,N)`. All words of one list have the same number `L` of letters, empty letters included, so its cost `2ML` is known before the list is found. As the cost of `Λ(n,N)` and `Λ'(n,N)` is at least `N`, only finitely many pairs `(n,N)` have to be looked at in each stage. So `w` is computable. ∎

## 10. Remark: countable families

*This remark was found by the second reader and checked by the author; it is not part of the theorem.* Let `G_1, G_2, ...` be groups with `d` chosen generators, and let `β_i` be the growth of `G_i`. Walking around a spanning tree one gets a word `τ_{i,n}` of length at most `2β_i(n)` whose route in `G_i` visits all of `B(n)`. In stage `j`, for each `i ≤ j`, take the largest `n` with `4β_i(n) ≤ 2^{j-i}`, if there is one (if `G_i` is finite and `4|G_i| ≤ 2^{j-i}`, take its diameter), and write `ττ^{-1}` for `τ = τ_{i,n}`. Stage `j` has fewer than `2^j` letters. Given `i` and `n`, let `j` be the smallest number with `2^{j-i} ≥ 4β_i(n)`. Then `2^{j-i} < 8β_i(n)`, and after stage `j`, that is after fewer than `2^{j+1} < 16·2^i·β_i(n)` steps, `B(n)` has been visited in `G_i`.

*Merging with `w`.* At the end of stage `j` add the next lists of `w`, in their order, as long as the letters added in this stage are at most `2^j`. This doubles the bound just given. If the first `p` letters of `w` are complete lists, they have all been added at the end of the first stage with `2^j ≥ p`, that is after at most `2·2^{j+1} ≤ 8p` steps. So the bounds for `w` hold with a larger constant.

There are only countably many finitely presented groups. Groups of polynomial growth are virtually nilpotent (Gromov), so they are finitely presented.

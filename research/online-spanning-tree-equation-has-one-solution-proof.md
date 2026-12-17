---
rg: 2
id: online-spanning-tree-equation-has-one-solution-proof
kind: route
title: "Take the square root: the equation becomes one for a distance; a game with a cut-off at size K separates every subsolution from every supersolution"
target: online-spanning-tree-equation-has-one-solution
requires: []
---

We use the notation of the claim. `S` is the set of `y = (y_1, y_2, ...)` with `y_i ≥ 0` and `Σ y_i ≤ 1`, with coordinatewise convergence; it is compact. `g(y) = 1 - Σ y_i`, `N(y) = Σ y_i/i`, `N_K(y) = Σ_(i ≤ K) y_i/i`. Since `N - N_K ≤ 1/(K+1)`, `N` is continuous on `S`. In the same way `ρ(y,z) = Σ |y_i - z_i|/i` is a metric for the topology of `S`. We write `[a]_+` for `max(a,0)`.

## 1. The equation

A *test function* `φ` is a `C^1` function of finitely many coordinates `y_1, ..., y_M`. Put `p_i = ∂φ/∂y_i`, with `p_i = 0` for `i > M`, and

`P_ij = i p_i + j p_j - (i+j) p_(i+j)`, `P_i = i p_i`,

`h(y,p) = (1/4) Σ_(i,j) y_i y_j [P_ij]_+^2 + (1/2) g(y) Σ_i y_i [P_i]_+^2`.

**The giant makes `h` continuous.** If `i ≤ M < j` then `P_ij = P_i`, and if `i, j > M` then `P_ij = 0`. So with `g_M(y) = 1 - Σ_(i ≤ M) y_i`

`h(y,p) = (1/4) Σ_(i,j ≤ M) y_i y_j [P_ij]_+^2 + (1/2) g_M(y) Σ_(i ≤ M) y_i [P_i]_+^2`.   (1)

This is a polynomial in `y_1, ..., y_M`. It is convex in `p`, and `h(y,λp) = λ^2 h(y,p)` for `λ ≥ 0`.

**Solutions.** Let `G: S -> [0,∞)`. It is a *subsolution* if it is upper semicontinuous and `h(z,Dφ(z)) ≤ G(z)` whenever `φ` is a test function and `G - φ` has a local maximum at `z`. It is a *supersolution* if it is lower semicontinuous and `h(z,Dφ(z)) ≥ G(z)` whenever `G - φ` has a local minimum at `z`. A *solution* is both. These are the usual viscosity solutions of M. Crandall and P.-L. Lions, for the equation `G = h(y,DG)`.

**The square root.** *Let `u = √G`. If `G` is a subsolution and `u - φ` has a local maximum at `z`, then `h(z,Dφ(z)) ≤ 1/4`. If `G` is a supersolution, `G(z) > 0`, and `u - φ` has a local minimum at `z`, then `h(z,Dφ(z)) ≥ 1/4`.*

*Proof.* If `G(z) > 0`, let `ψ = (u(z) + φ - φ(z))^2`. Near `z` the bracket is positive, so `G - ψ` has a local maximum (minimum) at `z`, and `Dψ(z) = 2u(z)Dφ(z)`. So `4G(z)h(z,Dφ(z)) ≤ G(z)` (or `≥`). If `G(z) = 0` in the first case, then `φ(y) - φ(z) ≥ u(y) - u(z) ≥ 0` near `z`. So `φ` does not decrease in any direction in which one can leave `z`. If `y_i y_j > 0` in (1), then one can leave `z` by merging pieces of sizes `i` and `j`, and `-P_ij` is the derivative of `φ` in this direction. So `P_ij ≤ 0`, and in the same way `P_i ≤ 0` if `y_i g_M > 0` (move mass from `i` to a size that is large, or to the giant). So `h(z,Dφ(z)) = 0`. QED

## 2. The game with a cut-off

Fix `K ≥ 1`, `A ≥ 1` and `n > K`. We have `n` vertices, some *ordinary* blocks of at most `K` vertices, and one special block, the *pool*, which contains all other vertices and one extra point that gets no offers. Between any two vertices in different blocks offers arrive as in the Poisson model, now on the time interval `[0,∞)`. An offer that is bought joins the two blocks. An ordinary block that gets more than `K` vertices joins the pool at once, for free. The buyer may stop at any time `t`, and then pays `t/4` and `A/n` for each ordinary block that is left, besides the prices.

Let `k_i` be the number of ordinary blocks of size `i`, let `x_i = i k_i/n`, and let `e_n(x)` be the smallest expected cost. By symmetry it depends only on `x = (x_1, ..., x_K)`. Stopping at once shows `0 ≤ e_n(x) ≤ A N_K(x) ≤ A`. For a type `τ`, that is `{i,j}` or `{i,pool}` with `i, j ≤ K`, let `n_τ` be the number of pairs of vertices of this type and `x^τ` the state after the merger.

**Lemma 1.**
(a) `(1/2) Σ_τ n_τ [e_n(x) - e_n(x^τ)]_+^2 ≤ 1/4`, with equality if `e_n(x) < A N_K(x)`.
(b) `|e_n(x) - e_n(x')| ≤ A Σ_i |x_i - x'_i|/i`.

*Proof.* (a) Define `e` by induction on the number of ordinary blocks: `e = 0` without such blocks, and otherwise `e(x)` is the smaller one of `A N_K(x)` and of the only solution `r` of `(1/2) Σ_τ n_τ [r - e(x^τ)]_+^2 = 1/4`. The solution exists and is unique, since some `n_τ` is positive (there is a second block, or the pool has `n - i > 0` vertices), and the left side is 0 for small `r`, then strictly increasing and unbounded. Clearly (a) holds for `e`. We show `e = e_n`. For any strategy let `Z_t` be the prices paid until `t`, plus `t/4`, plus `e` of the present state. If an offer of type `τ` is accepted at the rate `a`, its expected price per time is at least `a^2/2`, since accepting exactly the prices below `a` is the cheapest way. So the drift of `Z` is at least `1/4 + Σ_τ n_τ min_a (a^2/2 - a(e(x) - e(x^τ))) = 1/4 - (1/2) Σ_τ n_τ [e(x) - e(x^τ)]_+^2 ≥ 0`. At the end `e ≤ A N_K`. So every strategy costs at least `e`. (If the expected stopping time is infinite, so is the cost.) There is equality if one stops when `e(x) = A N_K(x)`, and otherwise buys at prices up to `[e(x) - e(x^τ)]_+`. The expected stopping time is then finite, since `Z` has drift 0.

(b) Let `x'` arise from `x` when one ordinary block `B` is put into the pool. *First, `e_n(x') ≤ e_n(x)`.* With the same offers the buyer at `x'` copies the best buyer at `x`, but skips offers inside one of the own blocks. Then the partition at `x'` stays coarser than the one at `x`, and its pool contains the other pool: this is preserved by mergers, and if an ordinary block at `x` gets too large, then the block at `x'` that contains it is the pool or also too large. So at the end there are at most as many ordinary blocks. *Second, `e_n(x) ≤ e_n(x') + A/n`.* The buyer at `x` copies the best buyer at `x'`. At all times the partition at `x'` arises from the one at `x` when the block that contains `B` is put into the pool. Indeed, mergers preserve this. If a block without `B` gets too large, this happens in both. If the block that contains `B` gets too large or joins the pool, then the two partitions agree from then on. So at the end there is at most one more ordinary block. For general `x`, `x'` go from both to the coordinatewise minimum, one block after the other. QED

**The pairs.** With `x_i = i k_i/n` the numbers `n_τ` are `n^2 x_i x_j` for `i < j`, `n^2 x_i^2/2 - n i x_i/2` for `i = j`, and `n^2 x_i g_K(x)` for the pool. So for numbers `P_τ` of the form in section 1

`(1/2) Σ_τ n_τ n^(-2) [P_τ]_+^2 = h(x,p) + O(1/n)`,   (2)

where `O` depends only on `K` and on a bound for `p`.

## 3. Comparison

**Theorem.** *Let `G` be a subsolution with `G(0) = 0`. Let `H` be a supersolution with `H(y) > 0` for `y ≠ 0`. Then `G ≤ H`.*

Let `w = √G` and `u = √H`. In this section `|.|` is the Euclidean norm of the first `K` coordinates, and `C` is a constant that depends only on `K` and `A`.

**Step 1: `w ≤ 2√N`.** Let `λ > 2`, `κ > 0`, and `ζ = λ√(N_K + κ)`. Let `z` be a maximum of `w - ζ` on `S`, and `m = z_1 + ... + z_K`. The derivatives of `ζ` are `μ/i` for `i ≤ K`, with `μ = λ/(2√(N_K(z)+κ))`. So `P_i = μ`, and `P_ij` is `μ` or `2μ`. By (1), `h(z,Dζ(z)) ≥ μ^2 (m^2/4 + (1-m)m/2) ≥ μ^2 m/4`. By section 1 this is at most `1/4`. So `λ^2 m/4 ≤ N_K(z) + κ ≤ m + κ`, that is, `m ≤ κ/(λ^2/4 - 1)`. Now for each `y` we have `w(y) - ζ(y) ≤ w(z)`. Let first `κ -> 0` and then `K -> ∞`. Then `z -> 0`, and since `w` is upper semicontinuous, `w(y) - λ√N(y) ≤ w(0) = 0`. Let `λ -> 2`.

**Step 2: if `x_n -> (y_1, ..., y_K)` for states `x_n` of the game, then `limsup e_n(x_n) ≤ u(y)`.** Suppose `e_n(x_n) > u(y) + 3σ` for infinitely many `n`, with `σ > 0`. Choose `η` in `(0,1)` with `ηu(y) ≤ σ`. For `ε > 0` let `(x,z)` be a maximum of

`Φ(x,z) = e_n(x) - (1+η)u(z) - |x-z|^2/ε`

over all states `x` and all `z` in `S`. For large `n` we have `Φ(x,z) ≥ Φ(x_n,y) ≥ σ`. We compare `x` with the state that one gets from `z` by rounding down. By Lemma 1(b), `|x-z|^2/ε ≤ C|x-z| + o(1)`, so `|x-z| ≤ Cε + o(1)`. Here and below `o(1)` is for `n -> ∞` with `ε` fixed. Let `p = 2(x-z)/ε`. It is bounded by `C` for large `n`.

* *`z ≠ 0`.* Otherwise `σ ≤ e_n(x) ≤ C|x| ≤ C(Cε + o(1))`, which is false for small `ε` and large `n`.
* *At `z`.* The function `u + |x - .|^2/((1+η)ε)` has a minimum at `z`, and `u(z) > 0`. So `h(z,p/(1+η)) ≥ 1/4`, that is, `h(z,p) ≥ (1+η)^2/4`.
* *At `x`.* For each type `Φ(x^τ,z) ≤ Φ(x,z)`. So `n(e_n(x) - e_n(x^τ)) ≥ P_τ - C/(nε)`. By Lemma 1(a) and (2), `h(x,p) ≤ 1/4 + o(1)`.

But `h(z,p) ≤ h(x,p) + C|x-z| ≤ 1/4 + Cε + o(1)`. For small `ε` and then large `n` this is a contradiction.

**Step 3: if `x_n -> (y_1, ..., y_K)`, then `w(y) ≤ liminf e_n(x_n) + β` with `β = 1/A + A/(K+1)`.** Suppose `w(y) > e_n(x_n) + β + 3σ` for infinitely many `n`. Choose `η` in `(0,1)` with `ηA ≤ σ`, and let `(x,z)` be a maximum of

`Φ(x,z) = w(z) - (1+η)e_n(x) - |x-z|^2/ε`.

For large `n` it is at least `β + σ`. As before, `|x-z| ≤ Cε + o(1)`. Let now `p = 2(z-x)/ε`.

* *`e_n(x) < A N_K(x)`.* Otherwise, by step 1 and `2√N ≤ AN + 1/A`, `Φ(x,z) ≤ A N(z) + 1/A - A N_K(x) ≤ β + C|x-z|`, which is less than `β + σ` for small `ε` and large `n`.
* *At `z`.* `w - |x - .|^2/ε` has a maximum at `z`. So `h(z,p) ≤ 1/4`.
* *At `x`.* For each type `Φ(x^τ,z) ≤ Φ(x,z)`. So `(1+η)n(e_n(x) - e_n(x^τ)) ≤ P_τ + C/(nε)`. By the equality in Lemma 1(a) and by (2), `(1+η)^2/4 ≤ h(x,p) + o(1)`.

But `h(x,p) ≤ h(z,p) + C|x-z| ≤ 1/4 + Cε + o(1)`, a contradiction.

**End of the proof.** By steps 2 and 3, `w(y) ≤ u(y) + 1/A + A/(K+1)` for all `K` and `A`. Let `K -> ∞` and then `A -> ∞`. QED

## 4. The finite recursion

Let `F_n(π)` be the smallest expected price of a spanning tree in the Poisson model, if at time 0 a forest with the partition `π` into components is given for free. Write `π+e` for the partition after the edge `e` between two blocks is added.

**Lemma 2.** *There is exactly one function `F ≥ 0` on the partitions with `F = 0` for one block, `F > 0` otherwise, and `F(π) = (1/2) Σ_e [F(π) - F(π+e)]_+^2`, where `e` runs over the edges between different blocks. It is `F_n`, and `F_n(π+e) < F_n(π)`.*

*Proof.* We go from coarse to fine. Let `π` have `k ≥ 2` blocks and let `a = min_e F(π+e)`. The function `q(r) = (1/2) Σ_e [r - F(π+e)]_+^2 - r` is convex, tends to `∞`, and is `-r` for `0 ≤ r ≤ a`. If `k ≥ 3`, then `a > 0`, so `q` has exactly one zero `r > 0`. If `k = 2`, all `F(π+e)` are 0, and the only positive zero is 2 divided by the number of edges `e`. This gives existence and uniqueness. Let `u` be the remaining time. For any strategy consider the price paid plus `F(π_t)/(u+δ)`, with `δ > 0`. As in Lemma 1, its drift is at least `(F(π_t) - (1/2) Σ_e [F(π_t) - F(π_t+e)]_+^2)/(u+δ)^2 = 0`. At the end `F = 0`. So the price is at least `F(π)/(1+δ)` for each `δ`. If one buys at prices up to `[F(π_t) - F(π_t+e)]_+/u`, then the price paid plus `F(π_t)/u` has drift 0, so the expected price is at most `F(π)`. While there are two blocks, mergers happen at a rate of at least a positive constant divided by `u`, so almost surely there is a tree at the end. The last claim: from `π+e` copy the best strategy for `π`, but skip offers inside one of the own blocks. The tree that is bought from `π` has a cycle together with `e`, so exactly one of its edges is skipped, and its expected price is positive. QED

This is Theorem 3 of the 2008 draft. The draft has the equation without `[.]_+` and asks for `F(π) > F(π+e)`; under this condition the two equations are the same. A note in the draft, signed "david", says that an argument for uniqueness is missing. Convexity of `q` is one.

**Lemma 3.** *Let `y`, `z` be the vectors of the partitions `π`, `π'` of `n` points: `y_i` is the fraction of the points in blocks of size `i`.*
(a) `F_n(π) ≤ 4(k-1)/n ≤ 4N(y)`, where `k` is the number of blocks (Aldous, Angel, Berestycki).
(b) `|√F_n(π) - √F_n(π')| ≤ 2√ρ(y,z)` (Z. He; this answers the "Claim" at the end of section 2.3 of the draft).
(c) `F_n(π) ≥ Σ y_i/i^2` if `k ≥ 2`.

*Proof.* (a) The function `4(k-1)/n` satisfies `(1/2) Σ_e (4/n)^2 ≥ 4(k-1)/n`, since there are at least `n(k-1)/2` edges between the blocks. So the strategy with the price limit `4/(nu)` costs at most this much. In time `h` instead of 1, all costs are divided by `h`.
(b) Let `π''` be coarser than `π`, with `b` blocks less. In the time `1-h` buy what the best buyer for `π''` buys. After that at most `b+1` blocks are left. Join them in the time `h`. So `F_n(π) ≤ F_n(π'')/(1-h) + 4b/(nh)`. The best `h` gives `√F_n(π) ≤ √F_n(π'') + 2√(b/n)`. Now `π` and `π'` have, after a renumbering of the points, for each `i` as many common blocks of size `i` as possible. Let `π''` consist of the common blocks and of one block with all other points. If `b_1` and `b_2` are the numbers of blocks of `π` and `π'` that are not common, then `b_1 + b_2 = nρ(y,z)`. As `F_n(π'') ≤ F_n(π')`, we get `√F_n(π) ≤ √F_n(π') + 2√(b_1/n)`, and the same with exchanged roles.
(c) For a block of size `i`, the first edge that is bought at it is chosen from offers with the rate `i(n-i)` at least as well as one can choose a single offer. This costs at least `2/(i(n-i)) ≥ 2/(in)` on average (Lemma 2 for two blocks). An edge is the first one for at most two blocks. So the price is at least half the sum over the blocks, which is `Σ y_i/i^2`. QED

## 5. The limit is the solution

**Theorem.** *There is a continuous `G: S -> [0,4]` such that `F_n(π_n) -> G(y)` whenever the vectors of `π_n` converge to `y`. It is a solution, `G(0) = 0`, and `G(y) ≥ Σ y_i/i^2 > 0` for `y ≠ 0`.*

*Proof.* Each `y` in `S` is a limit of vectors of partitions of `n` points: put the missing mass into one block. By Lemma 3(a), (b) and the theorem of Arzelà and Ascoli each sequence of numbers `n` has a subsequence along which `F_n` converges uniformly to a continuous function `G` on `S`, in the sense of the theorem. We have `G(0) = 0` (one block), and Lemma 3(c) gives the lower bound. We show that `G` is a solution. By section 3 there is only one, so all subsequences have the same limit.

Let `G - φ` have a local maximum at `z`, where `φ` depends on `y_1, ..., y_M`. We may increase `M` and add to `φ` a function of `y_1, ..., y_M` that is 0 near `z` and large elsewhere. So let the maximum be global. Let `φ' = φ + Σ_(i ≤ M) (y_i - z_i)^2`, and let `π_n` be a maximum of `F_n - φ'`, with vector `y_n`. Let `z'` be a limit point of the `y_n`. Then `G - φ'` has a maximum at `z'`. So `(G-φ)(z') ≥ (G-φ)(z) + Σ_(i ≤ M) (z'_i - z_i)^2`, and hence `z'_i = z_i` for `i ≤ M` and `G(z') = G(z)`. For each edge `e` between blocks of sizes `i` and `j` we get `n(F_n(π_n) - F_n(π_n+e)) ≥ P_ij + o(1)`, where `P_ij` belongs to `Dφ'(y_n)`, and where the left side is `≥ 0`, also if `i, j > M`. We insert this into Lemma 2. There are `n^2 y_i y_j` edges for `i ≠ j`, and `n^2 y_i^2/2 - O(in)` for `i = j`; the error matters only for `i ≤ M`. So `F_n(π_n) ≥ h(y_n,Dφ'(y_n)) - o(1)`. By (1) the right side depends only on the first `M` coordinates, so it converges to `h(z,Dφ(z))`, and the left side converges to `G(z') = G(z)`. So `G` is a subsolution. For a local minimum the same argument gives `0 ≤ n(F_n(π_n) - F_n(π_n+e)) ≤ P_ij + o(1)`, and `G(z) ≤ h(z,Dφ(z))`. QED

## 6. Differentiable solutions

**Corollary.** *Let `G: S -> [0,∞)` be continuous with `G(0) = 0` and `G > 0` elsewhere. Suppose that at each `y` the derivative of `G` exists in each direction in which one can leave `y` by a merger, that is, along `(i+j)δ_(i+j) - iδ_i - jδ_j` if `y_i y_j > 0` and along `-iδ_i` if `y_i g(y) > 0`. Let `D_ij ≥ 0` and `D_i ≥ 0` be minus these derivatives, and suppose*

`G(y) = (1/4) Σ_(i,j) y_i y_j D_ij^2 + (1/2) g(y) Σ_i y_i D_i^2` *for all `y`.*

*Then `G` is the limit of section 5.*

*Proof.* If `G - φ` has a local maximum at `z`, then `D_ij ≥ P_ij` and `D_i ≥ P_i` for all mergers that are possible at `z`. So `h(z,Dφ(z)) ≤ G(z)`. At a local minimum `0 ≤ D_ij ≤ P_ij` and `0 ≤ D_i ≤ P_i`, so `G(z) ≤ h(z,Dφ(z))`. So `G` is a solution. QED

The draft asks for `D_ij > 0` instead of `G > 0`. This is enough. Let `y ≠ 0`. First merge the blocks of size 1 in pairs until none is left, then those of size 2, then those of size 3, and so on. On this way `G` never increases, and it decreases strictly whenever something is merged, since `G` is continuous and has a negative derivative along the way. After step `m` there are no blocks of size at most `m`, so the way leads to 0 in `S`. If `y` is not 0, something is merged, so `G(y) > G(0) = 0`.

## 7. Certificates

**Theorem.** *`√G(y)` is the supremum of `w(y)` over all polynomials `w` in finitely many of the variables `y_i` with `w(0) = 0` and `h(z,Dw(z)) ≤ 1/4` for all `z` in `S`.*

*Proof.* *Upper bound.* Let `w` be such a polynomial and `U = ([w]_+)^2`. This is a `C^1` function of finitely many variables with `U(0) = 0` and `h(z,DU(z)) = 4 [w(z)]_+^2 h(z,Dw(z)) ≤ U(z)`. As in section 6, `U` is a subsolution. So `U ≤ G` by section 3.

*Construction.* Fix `K` and `A`. By Lemma 1(b) a subsequence of `e_n` converges uniformly to a Lipschitz function `e` on the set `S^K` of the `x = (x_1, ..., x_K)` with `x_i ≥ 0`, `Σ x_i ≤ 1`, and `e(0) = 0`. By steps 2 and 3 of section 3, applied to `G`, we have `e ≤ √G ≤ e + 1/A + A/(K+1)`. As in section 5, Lemma 1(a) shows `h(z,Dφ(z)) ≤ 1/4` if `e - φ` has a local maximum at `z`. In particular `h(x,De(x)) ≤ 1/4` at each interior point where `e` is differentiable, that is, almost everywhere. Let `θ` be a smooth probability density with compact support in the interior of `S^K`, and for `0 < η < 1` let `e_η(x) = ∫ e((1-η)x + ηξ) θ(ξ) dξ`. This is smooth near `S^K`. Since `h` is convex in `p`, and Lipschitz in `x` for bounded `p`,

`h(x,De_η(x)) ≤ (1-η)^2 ∫ h(x,De((1-η)x+ηξ)) θ(ξ) dξ ≤ 1/4 + Cη`.

By the theorem of Weierstrass there are polynomials that are close to `e_η` together with their first derivatives on `S^K`. Subtract the value at 0, which is small, and multiply by a number slightly below 1. This gives polynomials `w` as in the theorem that are as close to `e` as we like. QED

**Example (found by the referee).** For a function `w` of `y_1` alone, (1) with `M = 1` gives `h(y,Dw) = (1/2) y_1 (1 + y_1) w'(y_1)^2`. This is `1/4` for `w = √2 arcsinh √y_1`. The function `U = w^2 = 2 arcsinh(√y_1)^2` is smooth, also at 0, and `h(y,DU) = 4w^2 h(y,Dw) = U`. So `U` is a subsolution with `U(0) = 0`, and `G(y) ≥ 2 arcsinh(√y_1)^2` by section 3. For `y = (1, 0, 0, ...)` this is `1.5536...`.

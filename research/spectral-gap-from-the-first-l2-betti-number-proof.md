---
rg: 2
id: spectral-gap-from-the-first-l2-betti-number-proof
kind: route
title: "Average the energy of a fixed function over the free uniform spanning forest, and use Cheeger's argument for this average"
target: spectral-gap-from-the-first-l2-betti-number
requires: [enrichment-rate-betti-number-and-trees]
---

Notation as in the claim. Let `q = 1 + 2b`, `D = 2 + 2b = q + 1`, and `λ_* = (√q - 1)² = D - 2√q`. Then

> **(1)** `λ_*(2D - λ_*) = (D - 2√q)(D + 2√q) = (q+1)² - 4q = (q-1)² = 4b²`.

## 1. The forest

Let `𝔉` be the free uniform spanning forest of `Y`. From `enrichment-rate-betti-number-and-trees-proof`, Section 1, we use: its distribution is invariant under `G`, and the expected degree of each vertex in `𝔉` is `D` (Lyons; Benjamini, Lyons, Peres and Schramm). For an edge `e = {g, gx}`, `x ∈ S`, let `p_e = P(e ∈ 𝔉)`. By invariance it depends only on `x`; we also write `p_x`, and `p_x = p_{x⁻¹}`. So

> **(2)** `Σ_{x ∈ S} p_x = D`, *and* `1/s ≤ p_x ≤ 1`.

*Proof of the lower bound.* Let `e = {y, z}`, let `H` be a finite connected subgraph of `Y` that contains `e`, and `T` a uniform spanning tree of `H`. If `e ∉ T`, add `e` and delete the other edge at `y` of the cycle that is closed by `e`. Each spanning tree that contains `e` is obtained from at most `s` trees in this way (from itself, and from at most `s - 1` trees without `e`). So `P(e ∈ T) ≥ 1/s`, and `𝔉` is a limit of such `T`. ∎

> **(3)** *For every finite non-empty `K ⊂ G` we have `Σ p_e ≥ 2b|K|`, where the sum is over the edges `e` of `Y` with exactly one end in `K`.*

*Proof.* The sum of the degrees in `𝔉` over `K` is the number of the edges of `𝔉` with exactly one end in `K`, plus twice the number of those with both ends in `K`. The latter form a forest with vertex set `K`, so there are fewer than `|K|` of them. Take expectations: `D|K| ≤ Σ p_e + 2|K|`. ∎

## 2. The lower bound

Let `f ≥ 0` be a function on `G` with finite support and `‖f‖ = 1`. For an edge `e = {y, z}` let `a_e = |f(y) - f(z)|` and `c_e = f(y) + f(z)`. Let

`λ = Σ_e a_e² = ⟨Δf, f⟩` and `E = Σ_e p_e a_e²`.

So `E ≤ λ`. Here `E` is the expected energy of `f` on the forest.

> **(4)** `Σ_e p_e a_e c_e ≥ 2b`.

*Proof.* For `t > 0` let `K_t = {g : f(g)² > t}`, a finite set. For each edge, `a_ec_e = |f(y)² - f(z)²|` is the measure of the set of all `t` for which exactly one end of `e` is in `K_t`. So by (3) the left side is at least `∫ 2b|K_t| dt = 2b‖f‖² = 2b`. ∎

Every vertex is on one edge for each `x ∈ S`. So for all numbers `w_x = w_{x⁻¹}` and with `w_e = w_x` for `e = {g, gx}`

> **(5)** `Σ_e w_e(f(y)² + f(z)²) = Σ_{x ∈ S} w_x`.

Since `c_e² = 2(f(y)² + f(z)²) - a_e²`, this and (2) give

> **(6)** `Σ_e p_e c_e² = 2D - E`.

By (4), the inequality of Cauchy and Schwarz, and (6),

`4b² ≤ (Σ_e p_e a_e²)(Σ_e p_e c_e²) = E(2D - E)`.

By (1) the solutions of `E(2D - E) = 4b²` are `λ_*` and `2D - λ_*`. So `E ≥ λ_*`, and

> **(7)** `⟨Δf, f⟩ = λ ≥ E ≥ λ_*`.

`λ_0` is the infimum of `⟨Δf, f⟩` over all functions with finite support and norm 1, and replacing `f` by `|f|` does not make `⟨Δf, f⟩` larger. So `λ_0 ≥ λ_*`.

## 3. More precisely, and equality

Let `b > 0`. In (4) use the inequality of Cauchy and Schwarz in another way:

`4b² ≤ (Σ_e a_e²)(Σ_e p_e²c_e²) = λ · (Σ_e p_ec_e² - Σ_e p_e(1-p_e)c_e²)`.

By (6) and (7) the first sum in the bracket is at most `2D - λ_*`. Since `c_e² ≥ f(y)² + f(z)²`, the second one is by (5) and (2) at least

`w = Σ_{x ∈ S} p_x(1 - p_x) ≥ (1/s)·Σ_{x ∈ S}(1 - p_x) = (s - D)/s`.

So `4b² ≤ λ(2D - λ_* - w)`; in particular the bracket is positive. With (1)

`λ ≥ λ_* · (2D - λ_*)/(2D - λ_* - w) ≥ λ_*(1 + w/(2D)) ≥ λ_*(1 + (s-D)/(2Ds))`,

and `2D = 4(1+b)`. This is the second inequality of the theorem.

*Equality.* By (2) `s ≥ D`. If `s = D`, then all `p_x` are 1, so `𝔉 = Y` almost surely, and `Y` is a connected forest, a tree. If `Y` is a tree, then `𝔉 = Y`, since every finite connected subgraph is a tree and is its own spanning tree; so `s = D`, and `λ_0 = s - 2√(s-1) = λ_*` by Kesten's theorem (directly: `≥` is (7), and the functions `f_n` of Section 4 with `q = s - 1` show `≤`). So for `b > 0` we have `λ_0 = λ_*` exactly for trees. For `b = 0` we have `λ_* = 0`, and `λ_0 = 0` exactly if `G` is amenable, also by Kesten (*Full Banach mean values on countable groups*, Math. Scand. 7 (1959)). If `G` is amenable, then `λ_0 = 0`, so `b = 0` by (7). A tree with `b = 0` has `s = 2`, and then `G` is `Z` or `Z/2 * Z/2`, which are amenable. ∎

The upper bound `λ_0 ≤ s - 2√(s-1) = (√(s-1) - 1)²`, with equality only for trees, is Kesten's theorem on `ρ` (*Symmetric random walks on groups*, Trans. Amer. Math. Soc. 92 (1959)). With generators of order 2 it follows from Kesten's theorem on quotients (proved in this paper and in *Full Banach mean values on countable groups*; we quote it after Abért, Glasner and Virág, arXiv:1201.3399, Theorem 1): if `N` is a normal subgroup of a group `Γ` with a finite symmetric generating set, then the spectral radius for `Γ/N`, with the images of the generators, is at least the one for `Γ`, with equality exactly if `N` is amenable. Let `Γ` be the free product of one copy of `Z` for each pair `{x, x⁻¹} ⊂ S` with `x² ≠ 1` and one copy of `Z/2` for each `x ∈ S` with `x² = 1`. Its Cayley graph for the natural generators is the `s`-regular tree, and `G = Γ/N`. Suppose that `N` is amenable. If `s ≥ 3`, then `Γ` has no amenable normal subgroup except the trivial one, so `N = 1`. (By Kurosh's theorem an amenable subgroup `N ≠ 1` of `Γ` is `Z/2`, `Z` or `Z/2 * Z/2`. So exactly one edge or exactly one line of the tree is invariant under `N`. If `N` is normal, then `Γ` maps this edge or line to itself. But `Γ` is transitive on the vertices, so `s ≤ 2`.) If `s = 2`, then `Γ` is `Z` or `Z/2 * Z/2`, and `N = 1` because `G` is infinite. In both cases `Y` is the tree.

## 4. The corollaries

*Corollary 1.* If `Y` is not a tree, then `s` is an integer larger than `D`, so `s ≥ n`, and `(s-D)/s = 1 - D/s` increases with `s`. If `G` has no element of order 2, then `s` is even. The Cayley graph is a tree exactly for the free products of copies of `Z` and `Z/2` with the natural generators (see `enrichment-rate-betti-number-and-trees-proof`, Section 4).

*Corollary 2.* Whether one uses the left or the right regular representation makes no difference. Elements `x = 1` and the choice between `x` and `x⁻¹` do not matter for the maximum either, so we may take `S` as in the theorem. Let `u` be a unit vector with finite support and `f = |u|`. For `x ∈ S` let `N_x(u) = Σ_g |u(gx) - u(g)|²`. In `Σ_x p_xN_x(u)` each edge appears twice, so by (7), applied to `f`,

`Σ_{x ∈ S} p_xN_x(u) ≥ Σ_{x ∈ S} p_xN_x(f) = 2E ≥ 2λ_*`.

Because of `Σ p_x = D` there is an `x` with `N_x(u) ≥ 2λ_*/D = λ_*/(1+b)`. Functions with finite support are dense, so `α(G,S)² ≥ λ_*/(1+b)` for every `S`.

For `F_d` we have `b = d - 1`, and `λ_*/(1+b) = (2d - 2√(2d-1))/d`. Let `S` be a basis with its inverses, `q = 2d - 1`, and `f_n(g) = q^{-|g|/2}` for `|g| ≤ n` and 0 otherwise. The sphere of radius `k ≥ 1` has `(q+1)q^{k-1}` elements, so `‖f_n‖² = 1 + n(q+1)/q`, and `⟨Af_n, f_n⟩ = 2Σ_{k=1}^{n} (q+1)q^{k-1}q^{-k+1/2} = 2√q·n(q+1)/q`. So `⟨Af_n, f_n⟩/‖f_n‖² → 2√q`. The automorphisms of `F_d` that permute the basis and invert some of its elements preserve `f_n` and act transitively on `S`. So `N_x(f_n)` is the same for all `x ∈ S`, namely `2⟨Δf_n, f_n⟩/(2d)`, and after division by `‖f_n‖²` it tends to `(2d - 2√q)/d`. So `α(F_d,S)² ≤ λ_*/(1+b)`, and with the lower bound for all generating sets `α(F_d)² = α(F_d,S)² = 2 - 2√(2d-1)/d`.

*Corollary 3.* `√(1+2b) ≤ 1 + √λ_0`; take squares.

*The inequalities in the last question.* For a unit vector `u` with finite support `⟨Δu, u⟩ = ½Σ_{x ∈ S} N_x(u) ≥ ½ max_x N_x(u)`, so `λ_0(G,S) ≥ α(G,S)²/2`. For `u = |K|^{-1/2}1_K` the number `⟨Δu, u⟩` is the number of edges that leave `K`, divided by `|K|`. So `λ_0(G,S)` is at most the isoperimetric constant.

*The walker.* If the walker crosses each edge at his place at rate 1, then the probability that he is at the starting point at time `t` is `⟨e^{-tΔ}δ_1, δ_1⟩ ≤ e^{-λ_0t}`.

*The table.* For `Z/2 * Z/3` the graph `Y` arises from the 3-regular tree when each vertex is replaced by a triangle. The top of the spectrum of `A` is the larger solution of `μ² - μ - 3 = 2√2`, so `μ = 2.9654` and `λ_0 = 0.0346`. In `Z/3 * Z/3` each vertex is on two triangles, and `Y` is the line graph of the 3-regular tree; so the top of the spectrum is `1 + 2√2`, and `λ_0 = 3 - 2√2 = 0.1716`. For `Z/3 * Z` the number was computed with the formula for the norm of a sum of two free elements.

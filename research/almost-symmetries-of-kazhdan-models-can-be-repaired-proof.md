---
rg: 2
id: almost-symmetries-of-kazhdan-models-can-be-repaired-proof
kind: route
title: Melt the graph of the permutation inside V x V, where bad points are seen only twice; what remains is a partial bijection with a short border, and following it backwards completes it with at most four times as many defects as its border is long
target: almost-symmetries-of-kazhdan-models-can-be-repaired
requires: [kun-expander-theorem-with-linear-rate]
---

We use Sections 1 and 2 of `kun-expander-theorem-with-linear-rate-proof` with the same notation: `m = 2|S|`, the averaging operator `P`, the numbers `K`, `p ≤ 1/2` and `c = 36/(λ|S|)`, the melted set `M_J(T)` and the estimate (6) there. They hold for every action of `F` on a finite set, with constants that do not depend on the set.

## 1. The square

Let `F` act on `V × V` by `w(x, y) = (wx, wy)`. We write `P̂` for the averaging operator there. A pair `(x, y)` is bad only if `x ∈ B` or `y ∈ B`.

A set `T ⊆ V × V` is called a *partial bijection* if it has at most one point in each row and in each column. Two facts.

**(a) Melting keeps partial bijections.** Let `T` be a partial bijection and `f = P̂^K χ_T`. The operator `P̂` is an average of permutations `(x, y) -> (s^{±1}x, s^{±1}y)` and of the identity. So the function `x -> Σ_y f(x, y)` is `P^K` applied to `x -> Σ_y χ_T(x, y) ≤ 1`, hence at most 1. The same holds for columns. So in each row and in each column at most one value of `f` is larger than `1/2`. As the levels in Lemma 1 there are above `1/2`, the set given by Lemma 1 is a partial bijection. By induction `M_J(T)` is one.

**(b) Bad points are seen at most twice.** Let `B̂` be the set of bad points of `V × V`, and `ĝ = Σ_{k<JK} P̂^k χ_{B̂}`. As `χ_{B̂}(x, y) ≤ χ_B(x) + χ_B(y)`, we have `ĝ(x, y) ≤ ν(x) + ν(y)` with `ν = Σ_{k<JK} P^k χ_B`. So for a partial bijection `T`

    ⟨χ_T, ĝ⟩ ≤ 2Σ_x ν(x) = 2JK|B|.

Now let `g` be the given permutation, `T = {(x, gx) : x ∈ V}` its graph, and `a` the number of pairs `(x, s) ∈ V × S` with `g(sx) ≠ s g(x)`. The point `s(x, gx) = (sx, s g(x))` lies in `T` exactly when `g(sx) = s g(x)`. So `|∂T| = a`. By (6) there and (b) the partial bijection `U = M_J(T)` satisfies

    |U △ T| ≤ c·a + Λ|B|,    |∂U| ≤ p^J a + Λ|B|,                          (1)

where `Λ` depends only on `Γ`, `S`, the identity and `J`.

## 2. Completing a partial bijection

**Lemma.** Let `U ⊆ V × V` be a partial bijection. There is a permutation `g'` of `V` whose graph contains `U`, and which has at most `4|∂U|` defects. (The factor 4 is attained in small examples.)

*Proof.* `U` is the graph of a bijection `φ: X -> Y` between subsets of `V`. Let `x ∈ V \ X`. Put `x_0 = x`. If `x_i ∉ Y`, stop and put `ψ(x) = x_i`. If `x_i ∈ Y`, let `x_{i+1} = φ^{-1}(x_i)`, a point of `X`. This stops: if `x_i = x_j` with `i < j`, then `i` applications of `φ` give `x_0 = x_{j-i} ∈ X`, which is false. We call `x_0, ..., x_n` the *chain* of `x`. Different points of `V \ X` have disjoint chains, since from any point of a chain one gets back to its beginning by applying `φ` until one leaves `X`. The map `ψ: V \ X -> V \ Y` is a bijection: from `y ∈ V \ Y` one gets back by applying `φ` as long as possible. Let `g'` be `φ` on `X` and `ψ` on `V \ X`.

*Defects at x ∈ X.* If `s(x, φ(x)) ∈ U`, then `g'(sx) = s g'(x)`. So there are at most `|∂U|` pairs `(x, s)` of this kind with a defect.

*Defects at x ∉ X.* Let `x_0, ..., x_n` be the chain of `x`, and let `s ∈ S`. Suppose that

1. `s(x_{i+1}, x_i) ∈ U` for all `i < n`,
2. `sx_0 ∉ X`,
3. `sx_n ∉ Y`.

Then `sx_0, ..., sx_n` is the chain of `sx`, so `g'(sx) = sx_n = s g'(x)`. So every defect at `x ∉ X` violates one of the three conditions.

1. The pair `((x_{i+1}, x_i), s)` is in `∂U`. As the chains are disjoint, different `x` give different pairs. So there are at most `|∂U|` such defects.
2. `sx_0 ∈ X`. The point `u = (sx_0, φ(sx_0))` is in `U`. The point `s^{-1}u` has the first coordinate `x_0 ∉ X`, so it is not in `U`. So `(s^{-1}u, s)` is a pair that enters `U`, and it determines `x`. As many pairs enter `U` as leave it, so there are at most `|∂U|` such defects.
3. `sx_n ∈ Y`. In the same way, with `u = (φ^{-1}(sx_n), sx_n)`: the second coordinate of `s^{-1}u` is `x_n ∉ Y`. The point `x_n` determines the chain. Again there are at most `|∂U|` such defects.

Together there are at most `4|∂U|`. ∎

## 3. Proof of the theorem

Take `J = 4`, so that `4p^J ≤ 1/4`. Let `Λ` be the constant in (1) for this `J`. We may take `Λ ≥ 1`. By (1) and the lemma there is a permutation `g'` with at most

    a' ≤ a/4 + 4Λ|B|                                                    (2)

defects. If `(x, gx) ∈ U`, then `g'(x) = g(x)`. So `g'` and `g` differ at no more than `|T \ U| ≤ c·a + Λ|B|` points.

If `a ≤ 8Λ|B|`, there is nothing to do. Otherwise repeat this: `g_0 = g`, and `g_{i+1} = (g_i)'`, as long as the number `a_i` of defects of `g_i` is larger than `8Λ|B|`. Then `4Λ|B| < a_i/2`, so by (2) `a_{i+1} ≤ 3a_i/4`. As the `a_i` are integers, the process stops. In the step from `g_i` to `g_{i+1}` at most `(c + 1)a_i` points change. So altogether at most `(c + 1)Σ_i (3/4)^i a ≤ 4(c + 1)a` points change, and the last permutation has at most `8Λ|B|` defects. ∎

**Exact actions.** This proof is by the reader, harvest-ref-ag. Let the action of `F` on `V` be an action of `Γ`. For an orbit `O` of `Γ` on `V × V` let `r_O = |T ∩ O|/|O|`, and let `f` be the function with the value `r_O` on `O`. This is the orthogonal projection of `χ_T` to the invariant functions. It is also the average of `χ_T` over the finite group of permutations by which `Γ` acts. So all row sums and column sums of `f` are 1, and `U = {f > 1/2}` is a partial bijection. It is invariant, so by the lemma there is a permutation `g'` without defects whose graph contains `U`. As `Δ² - λΔ ≥ 0`, we have `Δ ≥ λ` on the functions that are orthogonal to the invariant ones. So

    Σ_O |O| r_O(1 - r_O) = ‖χ_T - f‖² ≤ ⟨Δχ_T, χ_T⟩/λ = |∂T|/(λ|S|) = a/(λ|S|).

The set `T \ U` lies in the orbits with `r_O ≤ 1/2`. So `|T \ U| = Σ r_O|O| ≤ 2Σ|O| r_O(1 - r_O) ≤ 2a/(λ|S|)`, where the first sum is over these orbits. So `g'` differs from `g` at no more than `2a/(λ|S|)` points. ∎

**Ultraproducts.** Let the permutations `g_n` give an element of the centralizer of `σ(Γ)`. For every `s ∈ S` we have `g_n(sx) = s g_n(x)` at all but `o(|X_n|)` points, along the ultrafilter. So `g_n` has `a_n = o(|X_n|)` defects. The theorem gives `g_n'` with at most `C·b_n·|X_n|` defects, which differs from `g_n` at no more than `C·a_n = o(|X_n|)` points. So the `g_n'` give the same element. ∎

## 4. The expanders are permuted

The argument is that of Alekseev and Thom, arXiv:2608.05362, Lemma 4.4; here the terms `G` and `Q` are added. Let `𝒫`, `G`, `Q` and `h` be as in Section 3 of `kun-expander-theorem-with-linear-rate-proof`. So the sets `P ∈ 𝒫` are disjoint, `|∂_P A| ≥ h|A|` for `A ⊆ P` with `|A| ≤ |P|/2`, `G` is the set of the other points, `Q = Σ|∂P|`, and `|G| + Q ≤ C|B|`. Let

    R = (a + Q)/h + |G|.

For `P, P' ∈ 𝒫` let `A(P, P') = P ∩ g^{-1}P'`. Let `(x, s)` be in `∂_P A(P, P')`. Then `x, sx ∈ P`, `gx ∈ P'` and `g(sx) ∉ P'`. So `g(sx) ≠ s g(x)`, or `(gx, s) ∈ ∂P'`. Different triples `(P, P', (x, s))` have different pairs `(x, s)`. So

    Σ_{P, P'} |∂_P A(P, P')| ≤ a + Q.                                              (3)

We say that `P` *has the image* `P'` if `|A(P, P')| > |P|/2`. There is at most one image; we write it `π(P)`. All other sets `A(P, P'')` have at most `|P|/2` points, so `|A(P, P'')| ≤ |∂_P A(P, P'')|/h`. Together with the points of `P` that `g` sends to `G` we get from (3)

    Σ |gP \ π(P)|  +  Σ |P|  ≤ R,                                                (4)

where the first sum is over the sets with an image and the second one over the sets without an image. The permutation `g^{-1}` has the same number `a` of defects. So (4) holds for `g^{-1}` too; we write `π'` for its images.

Call `P` *fine* if `P' = π(P)` exists, `π'(P')` exists, and `π'(P') = P`. On the fine sets `π` is injective. By (4) for `g` and for `g^{-1}`, and as `|P' \ gP| = |g^{-1}P' \ P|`,

    Σ_{P fine} |gP △ π(P)| ≤ 2R.

The sets that are not fine are small together:

- those without an image have together at most `R` points;
- if `P' = π(P)` has no image under `g^{-1}`, then `|P| < 2|P ∩ g^{-1}P'|`. For one `P'` these sets have together less than `2|P'|` points;
- if `P'' = π'(P') ≠ P`, then `|P| < 2|P ∩ g^{-1}P'|`, and `P ∩ g^{-1}P'` lies in `g^{-1}P' \ P''`. For one `P'` these sets have together less than `2|g^{-1}P' \ π'(P')|` points.

By (4) for `g^{-1}` the last two kinds have together at most `2R` points. So the sets that are not fine have together at most `3R` points, and `R ≤ a/h + C(1 + 1/h)|B|`. ∎

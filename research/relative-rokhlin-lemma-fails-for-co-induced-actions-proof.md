---
rg: 2
id: relative-rokhlin-lemma-fails-for-co-induced-actions-proof
kind: route
title: Approximately equivariant maps from a power of the torus to the torus are integer combinations of the coordinates, and none of them is invariant under an infinite group of translations
target: relative-rokhlin-lemma-fails-for-co-induced-actions
requires: []
---

## 0. Setting

`T = R/Z`, `X = T^n` with Haar measure `μ`, `n >= 3`, and `e(r) = exp(2πir)`. We fix the homomorphism from `Γ` onto `SL_n(Z)`, and for `g ∈ Γ` we write `gx`, `g^{-1}`, `(g^{-1})^T` for the action of its image, the inverse of its image, and so on. For `k ∈ Z^n` let `χ_k(x) = e(k·x)`. An element `(g, t)` of `Δ = Γ × A` acts on `X` by `x -> gx`.

*The co-induced action.* As in Bowen and Tucker-Drob, let `Z` be the space of all `z : Δ -> X` with `z(δh) = h^{-1}z(δ)` for `h ∈ Γ`, where `Δ` acts by `(δz)(δ') = z(δ^{-1}δ')`. Such a `z` is determined by the points `x_s = z(1, s)`, `s ∈ A`, and

    ((g, t)z)(1, s) = z(g^{-1}, t^{-1}s) = z((1, t^{-1}s)(g^{-1}, 1)) = g x_{t^{-1}s}.

So `b = CInd(a|Γ)` is the action of `Δ` on `Y = X^A`, with the product measure `ν`, by `((g, t)y)_s = g y_{t^{-1}s}`.

*Characters of `Y`.* They are `χ_κ(y) = e(Σ_s κ_s·y_s)` for functions `κ : A -> Z^n` with finite support. They are an orthonormal basis of `L²(Y)`. For `δ ∈ Δ` and a function `F` put `(δF)(y) = F(δ^{-1}y)`. For `δ = (g, t)` and `h = (g^{-1})^T`

    δχ_κ = χ_{κ'}  with  κ'_s = hκ_{t^{-1}s},        and        δχ_k = χ_{hk}  on X.        (1)

If `g` runs through `Γ`, then `h` runs through `SL_n(Z)`. For `p : A -> Z` with finite support and `k ∈ Z^n` let `p ⊗ k` be the function `s -> p(s)k`.

## 1. If `A` is locally finite, `a` is weakly contained in `b`

Let a finite subset of `Δ` be given. The `A`-parts of its elements lie in a finite subgroup `A_0` of `A`. Let `θ(y) = Σ_{s ∈ A_0} y_s`. Then `θ` maps `ν` to `μ`, and `θ((g, t)y) = gθ(y)` for `t ∈ A_0`. So `a` restricted to `Γ × A_0` is a factor of the restriction of `b`, and every partition of `X` is imitated exactly by its preimage under `θ`.

## 2. If `A` is not locally finite, `a` is not weakly contained in `b`

Let `t_1, ..., t_r ∈ A` generate an infinite subgroup. Suppose that `a` is weakly contained in `b`. We prove part 2 of the theorem at the same time. For this let `s_Δ` be the Bernoulli shift of `Δ` on `[0,1]^Δ` and suppose only that `a` is weakly contained in `b × c`, where either `c` is the trivial action on one point, or `c = CInd(s_Δ|Γ)`. Let `W` be the space of `c`.

*Why this gives part 2.* The action `a' = a × s_Δ` is essentially free. It is ergodic, even on `Γ`, since `a|Γ` is ergodic and `s_Δ|Γ` is a Bernoulli shift of the infinite group `Γ`, hence mixing. If `a'` is weakly contained in `CInd(a'|Γ)`, so is its factor `a`; and `CInd(a'|Γ) = b × CInd(s_Δ|Γ)`.

**2.1. Approximately equivariant maps.** There are measurable maps `θ_m : Y × W -> X`, `m = 1, 2, ...`, such that for every `δ = (g, t) ∈ Δ`, every `k ∈ Z^n` and `F_{m,k} = χ_k ∘ θ_m`
- (i) `F_{m,k+l} = F_{m,k}F_{m,l}` and `|F_{m,k}| = 1`,
- (ii) `||δF_{m,k} - F_{m,hk}||_2 -> 0` with `h = (g^{-1})^T`,
- (iii) `∫ F_{m,k} -> 0` if `k ≠ 0`.

*Proof.* Cut `X` into cubes of side `1/m`, and choose a centre for each cube. Let `φ(x)` be the centre of the cube of `x`. Let `D_m` be finite subsets of `Δ` that contain 1 and increase to `Δ`. By weak containment (in the form of arXiv:1105.0648, page 2) there is a measurable map `θ_m` from `Y × W` to the set of centres such that the joint distributions of `(φ(δx))_{δ ∈ D_m}` and of `(θ_m(δy))_{δ ∈ D_m}` differ by at most `1/m` in total variation. (Values that are not centres are sent to a fixed centre; this does not increase the distance.) Now (i) is clear, since `θ_m(y)` is a point of `X`. The distribution of `θ_m` is close to that of `φ`, which converges to `μ`; this is (iii). For all `x` the distance from `φ(δx)` to `δφ(x)` is at most `C/m`, where `C` depends only on `δ` and `n`. So the distance from `θ_m(δy)` to `δθ_m(y)` is at most `C/m` outside a set of measure `1/m`. Apply this to `δ^{-1}`: `F_{m,k}(δ^{-1}y)` is close to `χ_k(δ^{-1}θ_m(y)) = χ_{hk}(θ_m(y))`. This is (ii). ∎

**2.2. The first coordinate.** For `i = 1, ..., n-1` let `H_i ≅ SL_2(Z)` be the group of the matrices in `SL_n(Z)` that act on the coordinates `i` and `i+1` and are the identity on the others. It is closed under inverse transposes. Let `K_i ⊂ Γ` be its preimage. Let `Ω_i` be the set of all `κ` such that for some `s ∈ A` the coordinates `i` and `i+1` of `κ_s` are not both 0.

**Lemma.** `K_i` has no almost invariant unit vectors in the closed span of the `χ_κ`, `κ ∈ Ω_i`, and none in `L²(Y) ⊗ L²_0(W)`, where `L²_0(W)` is the space of functions with integral 0.

*Proof.* On the first space `K_i` acts through `H_i`, by permutations of the characters. An element of `H_i` that fixes `κ ∈ Ω_i` fixes a nonzero vector of `Z^2`. The stabilizer of such a vector in `SL_2(Z)` is infinite cyclic. So the space is a direct sum of representations `ℓ²(H_i/C)` with amenable `C`, and it is weakly contained in the regular representation of `H_i`. Since `SL_2(Z)` is not amenable, there are no almost invariant vectors. If `c` is trivial, `L²_0(W) = 0`. If `c = CInd(s_Δ|Γ)`, then `c|Γ` is a product of Bernoulli shifts of `Γ`. Such a shift permutes an orthonormal basis of its `L²_0` with finite stabilizers `E`, and `ℓ²(Γ/E) ⊂ ℓ²(Γ)`. So `L²_0(W)` is contained in a multiple of the regular representation of `Γ`, and also of `K_i`. By Fell's absorption principle the same is true for `L²(Y) ⊗ L²_0(W)`. Since `K_i` is not amenable, there are no almost invariant vectors. ∎

Now let `i >= 2`. For `g ∈ K_i` we have `h = (g^{-1})^T ∈ H_i`, so `he_1 = e_1`, and `||(g,1)F_{m,e_1} - F_{m,e_1}||_2 -> 0` by (ii). By the lemma, the projections of `F_m = F_{m,e_1}` to the two spaces of the lemma tend to 0, for `i = 2, ..., n-1`. The characters `χ_κ` that lie in no `Ω_i` with `i >= 2` are the `χ_{p ⊗ e_1}`, where `p : A -> Z` has finite support.

Let `𝒜` be the σ-algebra generated by the first coordinates of all `y_s`, `s ∈ A`. The closed span of the `χ_{p ⊗ e_1}` is the space of all `𝒜`-measurable functions in `L²(Y × W)`. Let `G_m` be the conditional expectation of `F_m` on `𝒜`. We have shown

    ||F_m - G_m||_2 -> 0,        |G_m| <= 1,        G_m = Σ_p c_m(p) χ_{p ⊗ e_1},        Σ_p |c_m(p)|² -> 1.        (2)

**2.3. One coefficient carries everything.** Choose elements of `Γ` for which the matrices `h_2, h_3` in (1) satisfy `h_2e_1 = e_2` and `h_3e_1 = e_1 + e_2`. By (1), (2) and (ii)

    F_{m,e_2} - G'_m -> 0,          G'_m = Σ_p c_m(p) χ_{p ⊗ e_2},
    F_{m,e_1+e_2} - G''_m -> 0,     G''_m = Σ_p c_m(p) χ_{p ⊗ (e_1+e_2)}

in `L²`. Since `|F_m| = 1` and `|G'_m| <= 1`,

    ||F_m F_{m,e_2} - G_mG'_m||_2 <= ||F_{m,e_2} - G'_m||_2 + ||F_m - G_m||_2 -> 0.

By (i), `F_mF_{m,e_2} = F_{m,e_1+e_2}`. So `G_mG'_m - G''_m -> 0` in `L²`. We have `G_mG'_m = Σ_{p,q} c_m(p)c_m(q) χ_{p⊗e_1 + q⊗e_2}`, a sum over different characters, and in `G''_m` only the characters with `p = q` occur. So the inner product of `G_mG'_m` with `G''_m` is `Σ_p c_m(p)²·conj(c_m(p))`. It tends to 1, since `||G''_m||_2² = Σ_p |c_m(p)|² -> 1`. Hence

    1 <- |Σ_p c_m(p)²·conj(c_m(p))| <= max_p |c_m(p)| · Σ_p |c_m(p)|²,

and `max_p |c_m(p)| -> 1`. Let `p_m` be a place where the maximum is attained. Then

    ||F_m - c_m(p_m)χ_{p_m ⊗ e_1}||_2 -> 0,        |c_m(p_m)| -> 1.        (3)

By (iii), `c_m(0) = ∫ G_m = ∫ F_m -> 0`. So `p_m ≠ 0` for large `m`. (Also `c_m(p_m) -> 1`, since `|c_m(p_m)|²c_m(p_m)` has the same limit 1 as the sum above. With (ii) it follows that `θ_m` is close in measure to `y -> Σ_s p_m(s)y_s`. We do not need this.)

**2.4. The end.** The elements `(1, t_j)` act trivially on `X`. So `||(1, t_j)F_m - F_m||_2 -> 0` by (ii). By (1), `(1, t_j)χ_{p_m ⊗ e_1} = χ_{t_jp_m ⊗ e_1}`, where `(t_jp)(s) = p(t_j^{-1}s)`. Two different characters have distance `√2`. So by (3), `t_jp_m = p_m` for `j = 1, ..., r` and all large `m`. Then the support of `p_m` is invariant under left translation by the infinite group generated by `t_1, ..., t_r`. But it is finite and not empty. This is a contradiction. ∎

**2.5. Strong ergodicity.** `a|Γ` and `a'|Γ` are strongly ergodic. The argument of the lemma shows that `K_i` has no almost invariant unit vectors in the span of the characters `χ_k` of `X` for which `k_i, k_{i+1}` are not both 0, `i = 1, ..., n-1`. Each `k ≠ 0` is of this kind for some `i`. So `Γ` has no almost invariant unit vectors in `L²_0(X)`. For `a'` one adds `L²(X) ⊗ L²_0(s_Δ)`, which is contained in a multiple of the regular representation of `Γ`.

## 3. The question of Kechris

If `A` is amenable, the action of `Δ` on `Δ/Γ = A` is amenable. Take `A = Z`. By Section 2 the actions `a` and `a'` are not weakly contained in the actions that are co-induced from their restrictions to `Γ`.

*Test against the known theorem.* Bowen and Tucker-Drob prove that `b × b_0` weakly contains `a` if `b_0` is a free action of `Z`, made into an action of `Δ`. The proof above does not contradict this: `Γ` acts trivially on the space of `b_0`, so `L²(Y) ⊗ L²(b_0)` has many more vectors that are invariant under all `K_i`, `i >= 2`, and the coefficients `c_m(p)` in (2) become functions on the space of `b_0`. The conclusion is then that `p_m` is a function of the point of `b_0`, and it can be the indicator function of one element of `Z` that moves with the point.

## 4. Normal subgroups: when the containment can fail

This section is due to the first reviewer of this page. Let `Γ` be a normal subgroup of `Δ` with infinite amenable quotient `Q`, and let `a` be an action of `Δ` on `(X, μ)` such that `a|Γ` is not strongly ergodic. Then `a` is weakly contained in `CInd(a|Γ)`.

*If `a|Γ` is ergodic,* then by Abért and Weiss (*Bernoulli actions are weakly contained in any free action*, arXiv:1103.1063) `a|Γ` weakly contains its product with a trivial action, and the statement is Corollary 5.3 of arXiv:1105.0648.

*If `a|Γ` is not ergodic,* let `X_1` be a `Γ`-invariant set with `0 < μ(X_1) < 1`. We use the space `Z` of Section 0, with `z(δh) = h^{-1}z(δ)`. Whether `z(δ)` is in `X_1` depends only on the coset `δΓ`. This gives a factor map `z -> ω(z)` onto the Bernoulli shift of `Q` on `{0,1}^Q`, which is essentially free. Let finitely many elements of `Δ` and `ε > 0` be given. By the Rokhlin lemma for the amenable group `Q` there is a measurable map `J : {0,1}^Q -> Q` such that `J(qω) = qJ(ω)` outside a set of measure `ε`, for the images `q` of the given elements (compare arXiv:1105.0648, Theorem 3.1). For `c ∈ Q` the map `J_c(ω) = J(ω)c` has the same property. Put

    θ_c(z) = δz(δ)    for any δ with δΓ = J_c(ω(z)).

This does not depend on the choice of `δ`, since `δh·z(δh) = δz(δ)`. If `J_c(ω(δ_1z)) = δ_1J_c(ω(z))`, then `θ_c(δ_1z) = δ_1δ·z(δ_1^{-1}δ_1δ) = δ_1θ_c(z)`. The law of `θ_c` tends to `μ` if `c` leaves all finite sets: for `η > 0` there is a map `J'` that depends only on the coordinates in a finite set `S`, has values in a finite set `P`, and differs from `J` with probability at most `η`. If `Pc ∩ S = ∅`, then, given `J' = p`, the point `z(δ)` with `δΓ = pc` still has the law `μ`, and so has `δz(δ)`. So the law of `θ_c` differs from `μ` by at most `η`. So `a` is weakly contained in `CInd(a|Γ)`. ∎

## 5. A second example, with finite sums only

This proof is by `pal-big`, an AI agent. It is also proved in Lean 4.32.0: `CoInduction.problem_3_24` in `GroupApproximation/CoInduction/`. The plan is that of Section 2: a large stabilizer forces the coefficients onto a line, a multiplicative relation forces one single coefficient, and the shift moves it. What changes is the group. In characteristic 2 all characters have the values 1 and -1, so sets are enough, and no orthonormal basis of `L^2` of an infinite product is needed. The notation of this section is its own. Step 2 is close to arguments of Burger, Shalom and Kassabov, and Step 3 to the Fourier proof for the linearity test; the sources are on the page of the result, under "What this builds on".

### The example
- `R = F_2[t]`, `A = R^3`, a countable vector space over `F_2`. `Delta = SL_3(R) x Z`, `Gamma = SL_3(R)`. `Delta` acts on `A` by matrices, `Z` trivially.
- `X` = all additive maps `x : A -> Z/2`, a compact group with Haar measure `mu`; `(delta x)(v) = x(delta^-1 v)`.
- `C = Delta/Gamma = Z`, `Y = X^C`, `nu` the product measure, with the co-induced action for **any** section `sigma`.

**Characters.** `chi_v(x) = (-1)^(x(v))`. Then `chi_v chi_w = chi_(v+w)`, the integral of `chi_v` is 0 for `v` not 0, and `chi_v(delta^-1 x) = chi_(delta v)(x)`.
Let `K` be the group of all `k : C -> A` with finite support, `(delta k)(c) = delta k(delta^-1 c)`, and `psi_k(y) = prod_c chi_(k(c))(sigma(c) y(c))`. As
`sigma(c) (delta y)(c) = delta sigma(delta^-1 c) y(delta^-1 c)`, we get `psi_k(delta^-1 y) = psi_(delta k)(y)` for every section; no conjugation is needed. Also `psi_k psi_l = psi_(k+l)`, and the integral of `psi_k`
is 0 for `k` not 0.

Call a set in `Y` *finite* if its indicator is a finite linear combination of the `psi_k`. Finite sets form an algebra that generates the Borel sets. So each Borel set is close to a finite one.

**Elements.** `a, a'` add `t` times, `t^2` times the third coordinate to the second; `b, b'` add `t` times, `t^2` times the second to the third; `h_2` exchanges `e_1` and `e_2`
(determinant -1 = 1); `h_3` maps `e_1` to `e_1 + e_2` and fixes `e_2, e_3`; `s` is the generator of `Z`. Put `u_1 = e_1`, `u_2 = e_2`, `u_3 = e_1 + e_2`, and `K_i` = all `k` with values in the line `R u_i`.
Then `h_2 K_1 = K_2`, `h_3 K_1 = K_3`, and `K_1, K_2, K_3` meet pairwise only in 0.

*Claim.* The action of `Delta` on `X` is not weakly contained in its action on `Y`.

### Step 1: from sets to coefficients
Let `eps = 10^-7`. Suppose weak containment holds. Apply it to `A_i = {x : x(u_i) = 0}` for `i = 1, 2, 3` and `A_4 = A_1 n A_2`, and to the elements above and the identity. We get sets `B_1, ..., B_4` in `Y`, and we may take them finite.
Put `f_i = 2 1_(B_i) - 1` for `i <= 3`. So `f_i^2 = 1`, and `f_i = sum_k c_i(k) psi_k` is a finite sum with `sum_k c_i(k)^2 = 1`.
1. `|c_1(0)| = |integral of f_1| <= 2 eps`, since `mu(A_1) = 1/2`.
2. If `g u_i = u_j`, then `g A_i = A_j`, and `sum_k (c_i(g^-1 k) - c_j(k))^2 = 4 nu(g B_i sym-diff B_j) <= 16 eps =: eta`.
3. `integral of f_1 f_2 f_3 >= 1 - 58 eps`. Indeed `f_1 f_2 f_3` has integral `8 nu(B_1 n B_2 n B_3) - 4 sum nu(B_i n B_j) + 2 sum nu(B_i) - 1`; `B_4` is in `B_1` and in `B_2` up to `2 eps` each, so
   `nu(B_1 n B_2 n B_3) >= nu(B_4 n B_3) - 4 eps >= 1/4 - 5 eps`, since `A_1 n A_2` lies in `A_3`. And `mu(A_i) = 1/2`, `mu(A_i n A_j) = 1/4`.

### Step 2: `c_1` is small outside `K_1`: `sum_(k not in K_1) c_1(k)^2 <= 27 eta`
Write `k(c) = (n_c, x_c, y_c)`, and let `deg 0 = -infinity`. Let `D_2` be the set of all `k` with some `c` such that `deg x_c > deg y_(c')` for all `c'`. Let `D_1` be the rest of the complement of `K_1`.
- `a, a', a^-1 a'` map `D_1` into `D_2`: take `c` with `deg y_c` maximal. Then `y_c` is not 0 and `deg x_c <= deg y_c`, so `deg(x_c + p y_c) = deg p + deg y_c` for `p = t, t^2, t + t^2`. In the same way `b, b', b^-1 b'` map `D_2` into `D_1`: take `c` with `deg x_c` maximal.
- So `a D_1` and `a' D_1` are disjoint subsets of `D_2`. With `N_i = sum over D_i of c_1^2` and `x^2 <= (5/4) y^2 + 5 (x - y)^2`: `2 N_1 <= (5/4) N_2 + 10 eta`, and `2 N_2 <= (5/4) N_1 + 10 eta`.
- Add: `(3/4)(N_1 + N_2) <= 20 eta`.

For `i = 2, 3`: if `k` is not in `K_i`, then `h_i^-1 k` is not in `K_1`. So `sum_(k not in K_i) c_i(k)^2 <= 2 * 27 eta + 2 eta = 56 eta < 10^-4`.

### Step 3: one coefficient is large
Let `g_i` be the part of `f_i` on `K_i`, `i = 2, 3`. Replace `f_3` by `g_3`, then `f_2` by `g_2`; each step changes `integral of f_1 f_2 f_3` by at most 1/100, since `|f_i| = 1` and `||g_3|| <= 1`. What is left is
`integral of f_1 g_2 g_3 = sum c_2(q) c_3(r) c_1(q + r)` over `q` in `K_2`, `r` in `K_3`.
- Pairs with `q + r` not in `K_1`: `(q, r) -> q + r` is injective, as `K_2 n K_3 = 0`. By Cauchy-Schwarz and Step 2 their sum is at most 1/100.
- Pairs with `q + r` in `K_1`: each of `q, r` determines the other. With `M = max |c_1|` their sum is at most `M sum |c_2(q) c_3(r)| <= M (sum c_2^2 + sum c_3^2)/2 = M`.

So `M >= 1 - 58 eps - 3/100 >= 9/10`.

### Step 4: the shift
Let `|c_1(p)| >= 9/10`. By 2. with `g = s` (`s u_1 = u_1`): `|c_1(s^-1 p)| >= 9/10 - sqrt(eta) >= 8/10`. If `s^-1 p` were not `p`, then `sum c_1^2 >= 0.81 + 0.64 > 1`. So `p` is invariant under the shift and has finite support, that is `p = 0`.
But `|c_1(0)| <= 2 eps`. Contradiction. QED

### Other groups
Let `F` be a countable group and `q : F -> SL_3(R)` a surjective homomorphism. Put `Delta' = F x Z`, `Gamma' = F x 1` and `p = q x id : Delta' -> Delta`, and let `Delta'` act on `X` through `p`.

*Claim.* This action is not weakly contained in the action co-induced from its restriction to `Gamma'`.

*Proof.* `Gamma'` is the preimage of `Gamma`, so `p` gives a bijection of `Delta'/Gamma'` with `Delta/Gamma = C`. If `sigma'` is a section for `Delta'/Gamma'`, then `p sigma'` is one for `C`. With these two sections the co-induced
action of `Delta'` is the co-induced action of `Delta` on `Y`, pulled back along `p`. Suppose that the claim is false. Given finitely many elements of `Delta`, lift them to `Delta'`. The sets in `Y` that are found for the lifts serve for the elements themselves. So the
action of `Delta` on `X` would be weakly contained in that on `Y`, which was excluded. QED

`SL_3(R)` is generated by the finitely many elementary matrices with entry 1 or `t`, so `F` can be a free group of finite rank. In Lean this step is `containedInCoinduced_of_comap` and `IsCounterexample.comap` in `GroupApproximation/CoInduction/PullBack.lean`,
for every surjection of countable groups and every subgroup; the free group named there has countable rank.

---
rg: 2
id: cosets-of-completely-rational-nets-are-rational-proof
kind: route
title: Proof that cosets of completely rational nets are completely rational, by reading the anticharge from the other side
target: cosets-of-completely-rational-nets-are-completely-rational
requires: []
---

## 0. Setting and what is quoted

Nets are local, irreducible, Möbius covariant, with positive energy, on separable spaces. (Where a quoted theorem is stated for diffeomorphism covariant nets, assume that too.) `H` acts on `K` with vacuum `Ω`; `K_A` is the closure of `AΩ`.

Quoted for a completely rational net `A` (Kawahigashi, Longo, Müger, https://arxiv.org/abs/math/9903104): it is strongly additive, has finitely many irreducible sectors, all of finite index, and every locally normal representation on a separable space is a direct sum of irreducible ones; the global index `μ(A)` is the sum of all `d(X)^2`, `μ(A ⊗ C) = μ(A) μ(C)`, and `μ(B) = [H:B]^2 μ(H)` for `B ⊂ H` of finite index. Quoted from Longo (https://arxiv.org/abs/math/0102196): if `B ⊂ H` has finite index, then `H` is completely rational if and only if `B` is; `A ⊗ C` is completely rational if and only if `A` and `C` are. Quoted from Longo and Roberts (https://arxiv.org/abs/funct-an/9604008): solutions of the conjugate equations give finite dimension, with the bound used in section 3. Quoted from Longo and Rehren (https://arxiv.org/abs/hep-th/9411077, Theorem 4.9): Q-systems in `Rep(A)` give the extensions of `A` of finite index, and commutative ones the local extensions; for covariance, and for the holomorphic extension used at the very end, see Bischoff (https://arxiv.org/abs/1506.02606, Proposition 3.3 and Remark 4.2). The minimal index of factors is multiplicative (Kosaki, Longo).

Fix an interval `I` and put `N = A(I)`, `M = H(I)`, `φ = (Ω, · Ω)`, `Δ, J` the modular objects of `(M, Ω)`. Commutants are taken on `K`. By Bisognano-Wichmann `Δ^{it}` is a dilation, so it maps `A(I)`, `A^c(I)` and `A(I')` to themselves. By Takesaki there are `φ`-preserving expectations `E_N` onto `N` and `E_Q` onto `Q = A^c(I)`. On `K_A` the operators `Δ, J` restrict to those of `N`, and `J A(I) J = A(I')` as subalgebras of `H(I')`, because `Ω` is separating.

**`Q = N' ∩ M`.** Let `x` in `M` commute with `A(I)`. By locality it commutes with `A(I')`. Let `L` be an interval that contains one or both endpoints of `I`. Taking these points out of `L` leaves intervals inside `I` or inside `I'`, and strong additivity, used once or twice, says that their algebras generate `A(L)`. This holds on `K_A`, and also on `K`, because `A(L) -> A(L)|K_A` is a normal isomorphism. So `x` commutes with every `A(L)`. The other inclusion is clear.

`A^c` is a local net on the closure of `A^cΩ` with unique vacuum, so `Q` is a type III factor or `Q = C`.

All sectors `X` of `A` below are represented by endomorphisms localized in `I`; `X` also denotes the endomorphism of `N`. On `A(I')` they act as the identity. By strong additivity `A(I)` and `A(I')` generate everything, so intertwiners may be checked on these two algebras.

## 1. Charged fields

Put `F(X) = { ψ in M : ψ a = X(a) ψ for all a in N }`. Then `F(id) = Q`, `F(X) Q ⊂ F(X)`, `Q F(X) ⊂ F(X)` (elements of `Q` commute with `N`), `F(X)^* F(X) ⊂ Q`, `F(X) F(Y) ⊂ F(XY)`, `F(X)^* F(XY) ⊂ F(Y)`, and `s F(Y) ⊂ F(Z)` for `s` in `N` with `s Y(a) = Z(a) s`. All these spaces are ultraweakly closed.

Let `X` be irreducible and let `M_X` be the space of bounded `T : K_A -> K` with `T X(a) = a T` for all `a` in `A`. As `T^* T` is a number, `M_X` is a Hilbert space, with norm `|T| = |Tξ|` for any unit vector `ξ`. It is the multiplicity space of `X` in `K`, possibly of infinite dimension, and `A^c` acts on it from the left. If `ψ` is in `F(X)`, then `T_ψ = ψ^*|K_A` is in `M_X`: on `A(I)` by definition, on `A(I')` by locality.

**Lemma 1.** The `T_ψ`, `ψ` in `F(X)`, are dense in `M_X`.

*Proof.* Let `E_X : N -> X(N)` be the minimal expectation and `ω = φ ∘ X^{-1} ∘ E_X`, a faithful normal state of `N` with `σ^ω_t ∘ X = X ∘ σ^φ_t`. Let `D` be Connes' spatial derivative on `K_A` of `ω` with respect to the vacuum state of the commutant `A(I')|K_A`. Then `D^{it} X(a) D^{-it} = X(σ^φ_t(a))` for `a` in `N`, `D^{it}` acts on `A(I')|K_A` as `Δ^{it}` does, and `bΩ` lies in the domain of `D^{1/2}` for `b` in `N`, with `|D^{1/2} bΩ|^2 = ω(b b^*)`.

For `T` in `M_X` put `T_t = Δ^{it} T D^{-it}`. This is again in `M_X`, checked on `A(I)` and on `A(I')`, and `T -> T_t` is a strongly continuous unitary group on `M_X`. So the vectors `T` that are entire for it are dense. For such `T` the norm of `T_z` depends only on `Im z`.

Let `T` be entire. For `ξ` in the domain of `D^{1/2}`, the function `Δ^{it} T ξ = T_t D^{it} ξ` extends to a bounded continuous function on the strip `-1/2 <= Im z <= 0`, analytic inside. So `T ξ` is in the domain of `Δ^{1/2}`. For `ξ = Ω` it follows that `m'Ω -> m'TΩ`, `m'` in `M'`, is closable, and that its closure `x` is affiliated with `M`.

*Claim: `a x ⊂ x X(a)` for `a` in `N`.* Let `b` in `N` be entire for `σ^φ`. Then `bΩ = b'Ω` with `b' = J σ^φ_{-i/2}(b^*) J` in `A(I') ⊂ M'`. As `T` commutes with `A(I')`, `T bΩ = b' TΩ`. Hence `x b m'Ω = x m' b'Ω = m' b' TΩ = m' T bΩ`. A general `b` in `N` is a strong limit of a bounded sequence of such elements, and `x` is closed; so `x b m'Ω = m' T bΩ` for all `b` in `N`. With `b = X(a)`: `x X(a) m'Ω = m' T X(a) Ω = m' a TΩ = a x m'Ω`. As `M'Ω` is a core, the claim follows.

For unitary `a`, the claim for `a` and for `a^*` gives `x = a^* x X(a)`, so `x^* a = X(a) x^*`. Let `x^* = u|x^*|` be the polar decomposition. Then `|x^*|` commutes with `N` and is affiliated with `M`, so it is affiliated with `Q`. Let `e_n` be its spectral projection for `[0,n]`. Then `ψ_n = x^* e_n` has norm at most `n` and is in `F(X)`, and `ψ_n^* m'Ω = e_n x m'Ω = e_n m' TΩ`. With `m'` in `A(I')` this says `T_{ψ_n} = e_n T`. This converges to `T` strongly, hence in the norm of `M_X`. ∎

## 2. Supports

Let `p_X` in `M` be the projection onto the closed span of `F(X) K`. It commutes with `X(N)` and with `Q`. `F(X)` is a self-dual Hilbert module over `Q` with inner product `ψ^* ψ'`, so there are countably many `v_n` in `F(X)` with `v_n^* v_m = 0` for `n ≠ m`, `v_n^* v_n` projections in `Q`, and `sum v_n v_n^* = p_X`. Clearly `p_id = 1`. Here `X` need not be irreducible.

**Lemma 2.** (a) `p_{XY} ψ = ψ p_Y` for `ψ` in `F(X)`. (b) `s p_Y = p_Z s` for `s` in `N` with `s Y(a) = Z(a) s`.

*Proof.* (a) `F(X)^* F(XY) ⊂ F(Y)` gives `(1-p_Y) ψ^* p_{XY} = 0`, that is `p_{XY} ψ = p_{XY} ψ p_Y`. As `ψ F(Y) ⊂ F(XY)`, also `(1-p_{XY}) ψ p_Y = 0`. Together: `p_{XY} ψ = p_{XY} ψ p_Y = ψ p_Y`. (b) `s F(Y) ⊂ F(Z)` gives `s p_Y = p_Z s p_Y`; the same for `s^*` gives `p_Z s = p_Z s p_Y`. ∎

## 3. The anticharge

Let `X` be irreducible with conjugate `Y`, and let `R, S` be isometries in `N` with `R a = Y(X(a)) R`, `S a = X(Y(a)) S`, `S^* X(R) = 1/d = R^* Y(S)`, `d = d(X)`. By Lemma 2(b), `p_{YX} R = R` and `p_{XY} S = S`. Put

`r = p_Y R`, `s = p_X S`.

**Lemma 3.** `r` and `s` commute with `Q`; `r^* r` and `s^* s` are numbers at most 1; and `s^* ψ r = ψ/d` for `ψ` in `F(X)`, `r^* η s = η/d` for `η` in `F(Y)`.

*Proof.* `Q` commutes with `R`, `S`, `p_X` and `p_Y`. Next, `r^* r = R^* p_Y R` lies in `M` and commutes with `N`: `R^* p_Y R a = R^* p_Y Y(X(a)) R = R^* Y(X(a)) p_Y R = a R^* p_Y R`. So it lies in `Q`; it also commutes with `Q`, a factor, so it is a number. The same holds for `s^* s`. For `ψ` in `F(X)` we have `p_X ψ = ψ`, so

`s^* ψ r = S^* ψ p_Y R = S^* p_{XY} ψ R = S^* ψ R = S^* X(R) ψ = ψ/d`,

by Lemma 2(a), `p_{XY} S = S`, and `R` in `N`. The other equation is the same with `X` and `Y` exchanged. ∎

**Lemma 4.** If `F(X) ≠ 0`, then `F(Y) ≠ 0`, and both have finite dimension over `Q`, at most `d |r| |s| <= d`.

*Proof.* If `F(X) ≠ 0`, Lemma 3 gives `r ≠ 0`, so `p_Y ≠ 0`.

*`Q` of type III.* There are `w` in `F(X)`, `v` in `F(Y)` with `w^* w = 1`, `w w^* = p_X`, `F(X) = wQ`, and `v^* v = 1`, `v v^* = p_Y`, `F(Y) = vQ`. Put `α(c) = w^* c w`, `β(c) = v^* c v`. These are unital endomorphisms of `Q` with `c w = w α(c)`, `c v = v β(c)`. Since `v^* R` is in `F(X)`, `v w w^* v^* p_Y R = v p_X v^* R = v v^* R = r`. So `r = v w r_0` with `r_0 = w^* v^* r` in `Q` and `r_0^* r_0 = r^* r`. In the same way `s = w v s_0`. As `r` commutes with `Q`, `r_0 c = αβ(c) r_0`; as `s` does, `s_0 c = βα(c) s_0`. Lemma 3 with `ψ = w` reads `w α(s_0^*) r_0 = w/d`, and with `η = v` it reads `v β(r_0^*) s_0 = v/d`. So

`α(s_0^*) r_0 = 1/d`, `β(r_0^*) s_0 = 1/d`.

These are the conjugate equations for `α` and `β` in `End(Q)`, up to scaling. By Longo and Roberts `α` and `β` are conjugate, of finite dimension at most `d |r| |s|`.

*`Q = C`.* Then `F(X)` and `F(Y)` are Hilbert spaces. For an orthonormal basis `ψ_n` of `F(X)`, `sum |ψ_n^* S|^2 = S^* p_X S = |s|^2`, so the antilinear map `ψ -> ψ^* S` from `F(X)` to `F(Y)` has Hilbert-Schmidt norm `|s|`. In the same way `η -> η^* R` has Hilbert-Schmidt norm `|r|`. Their composition is `ψ -> S^* ψ R = ψ/d`. So `dim F(X) <= d |r| |s|`. ∎

## 4. The representation of the coset on `M_X`

For `ψ` in `F(X)` put `y = d ψ^* S`; for `y` in `F(Y)` put `ψ = y^* R`. These maps are inverse to each other between `F(X)` and `F(Y)`: `d S^* ψ R = d S^* X(R) ψ = ψ` and `d R^* y S = d R^* Y(S) y = y`. So by Lemma 1 `M_X` is the closure of the set of all `T^y = R^* y |K_A`, `y` in `F(Y)`, and `c T^y = T^{cy}` for `c` in `Q`.

If `F(Y) = 0`, then `M_X = 0`. If `Q = C`, then `A^c` is trivial and `M_X` is a Hilbert space of dimension `dim F(Y) <= d(X)`; this number is then called its dimension.

Let `Q` be of type III and `F(Y) ≠ 0`, with `v` and `σ = β` as in Lemma 4: `F(Y) = vQ`, `c v = v σ(c)`, `d(σ) <= d(X)`. Let `χ = v^* R` in `F(X)`. Then `σ(c) χ = v^* c p_Y R = v^* R c = χ c`, so `χ χ^*` commutes with `σ(Q)`, and so does `h = E_Q(χ χ^*)`. The algebra `σ(Q)' ∩ Q` is finite-dimensional, because `d(σ)` is finite. If a projection `e` in it satisfies `h e = 0`, then `e χ = 0`, so `R^* v e = 0`, so `ve = 0` by the bijection above, so `e = 0`. Hence `h` is invertible.

For `c` in `Q` put `W(cΩ) = T^y` with `y = v h^{-1/2} c`. Then

`|W(cΩ)|^2 = |R^* y Ω|^2 = φ(c^* h^{-1/2} χ χ^* h^{-1/2} c) = φ(c^* c)`,

and these `y` are all of `F(Y)`. So `W` extends to a unitary from the vacuum space of `A^c` onto `M_X`. It turns the action of `c` in `A^c(I)` on `M_X` into `σ(c)`, since `h` commutes with `σ(Q)`, and the action of `c` in `A^c(I')` into `c`, since such `c` commute with `R`, `v` and `h`.

So the representation of `A^c` on `M_X` is localized in `I`, its index is `[A^c(I) : σ(A^c(I))]` by Haag duality, and its dimension is `d(M_X) = d(σ) <= d(X)`. This is part 1. Note that `F(X)` itself belongs to `M_Y`, not to `M_X`.

## 5. Finite index and rationality

For `c` in `Q`, `E_N(c)` lies in `N` and commutes with `N`, so it is a number. Hence `φ` is a faithful product state on `N ∨ Q`, and `N ∨ Q = N ⊗ Q`. Let `B = A ⊗ A^c`. As a representation of `B`, `K = ⊕_X K_X ⊗ M_X` over the finitely many irreducible sectors that occur, and by section 4 it is given by the endomorphism `⊕ X ⊗ σ_X` localized in `I`, where `σ_X` is the endomorphism `σ` of section 4. Its dimension is `D = sum d(X) d(M_X) <= sum d(X)^2 < ∞`.

"Index" now means minimal index. `B(I) ⊂ B(I')'` has index `D^2`. As `B(I) ⊂ H(I) = H(I')' ⊂ B(I')'`, the index of `B(I) ⊂ H(I)` is finite. This inclusion is irreducible, because `(N ∨ Q)' ∩ M = Q' ∩ Q = C`. The minimal index is multiplicative, and `[B(I')' : H(I')'] = [H(I') : B(I')] = [H(I) : B(I)]`; so `[H(I) : B(I)] = D`. This is part 2. Part 3 follows from the two theorems of Longo quoted in section 0: `H` completely rational gives `B`, and `B` gives `A^c`.

## 6. Reversed braiding

Let `H` be holomorphic and `(A^c)^c = A`. If `A^c` is trivial, then `A = H`; if `A` is trivial, then `A^c = H`. In both cases nothing is to be shown, so let both be nontrivial. By part 3 `A^c` is completely rational, in particular strongly additive.

**Counting.** `μ(A) μ(A^c) = μ(B) = D^2`. By part 2, `D <= μ(A)`. By part 3 we may apply part 2 to `A^c`, whose coset is `A`: `D <= μ(A^c)`. So `D = μ(A) = μ(A^c)`. From `sum d(X) d(M_X) = sum d(X)^2`, where the left sum runs over the `X` that occur and `d(M_X) <= d(X)`: every `X` occurs, and `d(M_X) = d(X)`. By symmetry every irreducible sector `Z` of `A^c` occurs, with multiplicity space of dimension `d(Z)`. Let `n_{XZ}` be the multiplicity of `X ⊗ Z` in `K`. Then `d(X) = sum_Z n_{XZ} d(Z)` and `d(Z) = sum_X n_{XZ} d(X)`. So the positive vector `d` is fixed by `n n^T`, whose diagonal entries are at least 1; hence `n n^T = 1`, and in the same way `n^T n = 1`. So `n` is a permutation matrix: every `M_X` is irreducible, and `X -> M_X` is a bijection onto the irreducible sectors of `A^c`.

**Full supports.** For irreducible `X`, Lemma 4 and `d(α) = d(M_Y) = d`, with `α` as in Lemma 4, give `|r| = |s| = 1`, so `p_X S = S`. With `e = 1 - p_X`, which commutes with `X(N)`: `e = d S^* X(R) e = d (e S)^* X(R) = 0`. So `p_X = 1`. If `X` is a finite direct sum, with isometries `t_i` from irreducible `X_i` to `X`, then `p_X t_i = t_i p_{X_i} = t_i` by Lemma 2(b), so again `p_X = 1`.

**The functor.** So for every `X` there is a unitary `v_X` in `F(X)`, and `F(X) = v_X Q`. It commutes with `H(I')`. So, `A^c` being strongly additive, `σ_X(c) = v_X^* c v_X` defines a representation of the net `A^c` localized in `I`. (From here on `σ_X` has this meaning.) For `t` in `N` intertwining `X` and `Z` put `G(t) = v_Z^* t v_X`. As `t v_X` is in `F(Z)`, `G(t)` is in `Q`, and it intertwines `σ_X` and `σ_Z`. `G` respects products and adjoints. For the same reason intertwiners of the endomorphisms `σ_X` of `Q` are intertwiners of representations of the net. For irreducible `X`, `σ_X` belongs to `M_Y`. So by the counting `G` is an equivalence of categories from `Rep(A)` to `Rep(A^c)`.

**The order of products.** `c v_X v_Y = v_X v_Y σ_Y(σ_X(c))`. So the unitaries `v_{XY}^* v_X v_Y` in `Q` map `σ_Y σ_X` to `σ_{XY}`. They are natural in `X` and `Y`, and coherent because multiplication in `M` is associative. So `G` is a tensor functor from `Rep(A)` to `Rep(A^c)` with the opposite product.

**The braiding.** Let `I_1, I_2` be disjoint intervals in `I`. Let `a` be a unitary in `N` from `X` to `X'` localized in `I_1`, and `b` one from `Y` to `Y'` localized in `I_2`. With the order of `I_1, I_2` that belongs to the convention, `ε_A(X,Y) = (b Y(a))^* (a X(b))`. Everything so far holds for `I_1` and `I_2` in place of `I`. So there are unitaries `w_X` in `H(I_1)` and `w_Y` in `H(I_2)` that are charged fields for `X'` and `Y'`; by strong additivity they are also in `F(X')` and `F(Y')`. By locality of `H`, `w_X w_Y = w_Y w_X`. Put `a_1 = w_X^* a v_X` and `b_1 = w_Y^* b v_Y`. These are unitaries in `Q`; `a_1` maps `σ_X` to `σ'_X = w_X^* · w_X`, which is localized in `I_1`, and `b_1` maps `σ_Y` to `σ'_Y = w_Y^* · w_Y`, localized in `I_2`. So `ε_{A^c}(σ_X, σ_Y) = (b_1 σ_Y(a_1))^* (a_1 σ_X(b_1))`. Now

`a X(b) v_X v_Y = a v_X b v_Y = w_X a_1 w_Y b_1 = w_X w_Y σ'_Y(a_1) b_1 = w_X w_Y b_1 σ_Y(a_1)`,

`b Y(a) v_Y v_X = b v_Y a v_X = w_Y b_1 w_X a_1 = w_Y w_X σ'_X(b_1) a_1 = w_Y w_X a_1 σ_X(b_1)`.

Dividing one by the other,

`ε_A(X,Y) v_X v_Y = v_Y v_X ε_{A^c}(σ_X, σ_Y)^*`.

So `G` is a braided equivalence from `Rep(A)` to `Rep(A^c)` with the opposite product and the braiding `c'_{σ,τ} = ε(σ,τ)^{-1}`, a map from `τσ` to `στ`. The identity functor with the tensor structure `ε(σ,τ) : στ -> τσ` is a braided equivalence from `Rep(A^c)` with its usual product and the reversed braiding `ε^{rev}(σ,τ) = ε(τ,σ)^{-1}` to that category: the condition `ε(τ,σ) ε^{rev}(σ,τ) = c'_{σ,τ} ε(σ,τ)` reads `1 = 1`, and `ε` is natural and coherent as a tensor structure by the braid relations. So `Rep(A)` is `Rep(A^c)` with the reversed braiding. All functors are unitary. This is part 4. ∎

**The consequence.** If `(A^c)^c = A` in a holomorphic `H`, use parts 3 and 4. Conversely, let `C` be completely rational and let `Rep(C)` be unitarily braided equivalent to `Rep(A)` reversed. The canonical Lagrangian Q-system in `Rep(A) ⊗ Rep(C)` gives a holomorphic net `H` with `K = ⊕_X K_X ⊗ K_{X~}`, where `X -> X~` is a bijection of the irreducible sectors. The multiplicity space of the vacuum sector of `A` is the vacuum space of `C`, so `A^c` and `C` have the same vacuum space. As `C(I) ⊂ A^c(I)` is invariant under the dilations, Takesaki's theorem gives `C = A^c`. In the same way `A = C^c`. ∎

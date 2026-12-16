---
rg: 2
id: free-group-frobenius-actions-as-finite-limits-proof
kind: route
title: "Second derived subgroups of Frobenius complements have at most 120 elements; conversely metacyclic complements of order rp^2 separate the elements of F/F'', they act without fixed points on free nilpotent groups of class below p, and suitable elements there satisfy no relation from a given finite set"
target: free-group-frobenius-actions-as-finite-limits
requires: []
---

Notation: `[x,y] = xyx^{-1}y^{-1}`, `G'` and `G''` are the first and second derived subgroup. A finite Frobenius pair `(Γ,C)` has a *kernel* `K`, the set of 1 and all elements that are not in a conjugate of `C`; `K` is a normal subgroup and `Γ = K ⋊ C` (Frobenius), `K` is nilpotent (Thompson, Proc. Nat. Acad. Sci. 45 (1959)), and every nontrivial element of `C` acts on `K` by conjugation without nontrivial fixed points. Conversely, if a finite group `C ≠ 1` acts on a finite group `K ≠ 1` such that every nontrivial element of `C` has only the trivial fixed point, then `(K ⋊ C, C)` is a Frobenius pair. The groups `C` that occur are the *Frobenius complements*. Every element of `Γ − K` lies in exactly one conjugate of `C`. See D. Passman, *Permutation groups*, Sections 17 and 18, or B. Huppert, *Endliche Gruppen I*, V.8.

## 1. Finite Frobenius complements

**Lemma 1.** Let `C` be a finite Frobenius complement. Then `|C''| ≤ 120`, and `C` has a normal metabelian subgroup of index at most 240.

*Proof.* We use Zassenhaus' theorems (Passman, Theorems 18.2 and 18.6). If `C` is soluble, it has a normal subgroup `C_0` with cyclic Sylow subgroups such that `C/C_0` is isomorphic to a subgroup of `S_4`. If `C` is not soluble, it has a normal subgroup `C_1 = SL_2(5) × M` of index at most 2, where `M` has cyclic Sylow subgroups and order prime to 30. In the second case let `C_0 = M`; it is characteristic in `C_1`, so normal in `C`. A group with cyclic Sylow subgroups is metacyclic, and `C_0'` and `C_0/C_0'` are cyclic. This proves the second statement.

The automorphism group of a cyclic group is abelian, so `C'` centralises every cyclic normal subgroup and every cyclic normal section of `C`. So `C'` centralises `C_0'` and `C_0/C_0'`. Let `D = C' ∩ C_0`. Then `[D,D] ≤ C_0'` is central in `D`, so `D` is nilpotent; its Sylow subgroups are cyclic, so `D` is cyclic. `D` is normal in `C`, so it is central in `C'`. The quotient `Y = C'/D` is isomorphic to `(C/C_0)'`. As `D` is central in `X = C'`, the group `X' ∩ D` is a homomorphic image of the Schur multiplier of `Y`, and `|X'| ≤ |Y'|·|M(Y)|`.

If `C` is soluble, `Y` is a subgroup of `S_4' = A_4`. `Y` is cyclic, a four-group or `A_4`, and `|Y'|·|M(Y)|` is 1, 2 or 4·2 = 8. If `C` is not soluble, `C/M` contains `SL_2(5)` with index at most 2, so `Y = SL_2(5)`, which is perfect with trivial multiplier, and `|C''| = |X'| ≤ 120`. ∎

## 2. Proof of Theorem 1

Let `(G,H)` be the limit of the finite Frobenius pairs `(G_n,H_n)`, with kernels `K_n`. For `g ∈ G` choose a word that represents `g`, and let `g_n` be its value in `G_n`; for two choices the values are equal for almost all `n`.

(a) Let `g ∈ H ∩ G''`. We can choose the word in the second derived subgroup of the free group. For almost all `n` we have `g_n ∈ H_n ∩ G_n''`. The projection `G_n = K_n ⋊ H_n -> H_n` maps `G_n''` to `H_n''` and is the identity on `H_n`. So `g_n ∈ H_n''`. If `H ∩ G''` had more than 120 elements, 121 of them would have different images in `H_n''` for almost all `n`, against Lemma 1. If `H` is torsion-free, the finite group `H ∩ G''` is trivial, and `H'' ≤ H ∩ G'' = 1`.

(b) Let `ω` be a non-principal ultrafilter on the natural numbers, and let `N` be the set of all `g ∈ G` such that `g_n ∈ K_n` for `ω`-almost all `n`. This is a normal subgroup. If `g ∈ N` fixes a point of `G/H`, then a conjugate `g'` of `g` is in `N ∩ H`, so `g'_n ∈ K_n ∩ H_n = 1` for `ω`-almost all `n`, and `g' = 1`. So `N` acts freely. If `g_1,...,g_k ∈ N`, then for infinitely many `n` all `g_{i,n}` are in `K_n`, and `⟨g_1,...,g_k⟩` is the limit of the finite nilpotent groups `⟨g_{1,n},...,g_{k,n}⟩ ≤ K_n` for these `n`. The maps `G_n -> G_n/K_n ≅ H_n` give an embedding of `G/N` in the ultraproduct of the `H_n`. By Lemma 1 this ultraproduct has a normal metabelian subgroup of index at most 240, and so has `G/N`.

(c) Let `h ∈ H` have prime order `p`. For almost all `n` the element `h_n ∈ H_n` has order `p`, and it acts on `K_n` without nontrivial fixed points. By Higman's theorem (J. London Math. Soc. 32 (1957)) `K_n` is nilpotent of class at most `h(p)`. For `p = 2` `K_n` is abelian (Burnside). So `N` is nilpotent of class at most `h(p)`, respectively abelian, and `G` is virtually soluble by (b). ∎

## 3. Theorem 2: the condition is necessary, and a reduction

Let `F` be free of rank `m ≥ 2`, with basis `x_1,...,x_m`, and `H` malnormal, `1 ≠ H < F`. If `(F,H)` is a limit of finite Frobenius pairs, then `H ∩ F'' = 1` by Theorem 1 (a).

Conversely let `H ∩ F'' = 1`. Then `H` embeds in `F/F''`, so it is a metabelian free group, and hence cyclic, `H = ⟨h⟩` with `h ∉ F''`. As `H` is malnormal, it is a maximal cyclic subgroup.

**Proposition 2.** Let `W ⊂ F − 1` be finite and `h ∈ F − F''`. There are a finite Frobenius pair `(Γ,C)` with kernel `K` and a homomorphism `θ: F -> Γ` with `θ(w) ≠ 1` for all `w ∈ W` and `θ(h) ∉ K`.

*Proposition 2 implies Theorem 2.* Let `W_1 ⊂ W_2 ⊂ ...` be finite sets with union `F − 1`, and let `(Γ_n,C_n)`, `θ_n` be as in the proposition, for `W_n` and `h`. After conjugation `θ_n(h) ∈ C_n`. After passing to a subsequence we may assume that for every `w ∈ F` either `θ_n(w) ∈ C_n` for almost all `n`, or `θ_n(w) ∉ C_n` for almost all `n`. Let `H_∞` be the subgroup of the elements of the first kind. `h ∈ H_∞`.

`H_∞` is malnormal in `F` or equal to `F`: let `1 ≠ u ∈ H_∞ ∩ gH_∞g^{-1}`. For almost all `n` we have `1 ≠ θ_n(u) ∈ C_n ∩ θ_n(g)C_nθ_n(g)^{-1}`, so `θ_n(g) ∈ C_n`. Hence `g ∈ H_∞`.

`H_∞ ≠ F`: otherwise `θ_n(F) ≤ C_n` for almost all `n`, and `|θ_n(F'')| ≤ 120` by Lemma 1. But 121 different elements of `F''` have different images for almost all `n`.

So some `x_i` is not in `H_∞`, and `θ_n(x_i) ∉ C_n` for almost all `n`. Hence for almost all `n` the group `C_n ∩ θ_n(F)` is a proper nontrivial malnormal subgroup of `θ_n(F)`, and `(F,H_∞)` is the limit of the finite Frobenius pairs `(θ_n(F), C_n ∩ θ_n(F))`. By Theorem 1 (a) `H_∞ ∩ F'' = 1`, so `H_∞` is cyclic. It contains `h`, and `⟨h⟩` is a maximal cyclic subgroup. So `H_∞ = ⟨h⟩ = H`. ∎

## 4. Proof of Proposition 2

We may assume `h ∈ W`. Let `Φ = F/F''`. Let `D_1,...,D_m: F -> Z[F]` be the Fox derivatives: `D_i(uv) = D_i(u) + uD_i(v)`, `D_i(x_j) = δ_{ij}`. We use two cases of a theorem of Magnus (Ann. of Math. 40 (1939); in terms of Fox derivatives). For a normal subgroup `R` of `F`, the map `w ↦ (D_1(w),...,D_m(w))`, with values in `Z[F/R]^m`, is a homomorphism on `R` with kernel `[R,R]`. We use this for `R = F'` and for `R = F''`.

### 4.1. Data that depend only on W

(i) `F''` is free. Let `r_1,...,r_s` be elements of a free basis of `F''` such that `W ∩ F'' ⊂ ⟨r_1,...,r_s⟩`. Write every `w ∈ W ∩ F''` as a reduced word in the `r_j`; let `c ≥ 2` be larger than the number of syllables `r_j^{k}` in each of these words, and `k_0` larger than the absolute values of all exponents.

(ii) Let `d_j ∈ Z[Φ]^m` be the image of `(D_1(r_j),...,D_m(r_j))`. By Magnus' theorem for `R = F''` the `d_j` are linearly independent over `Z`, because the images of the `r_j` in `F''/F'''` are. So they are linearly independent modulo `q` for all primes `q` outside a finite set. Let `S ⊂ Φ` be a finite set that contains 1 and the supports of all components of all `d_j`.

(iii) Let `W^* ⊂ F − F''` be a finite set that contains `W − F''`, and for any two different elements `φ, φ' ∈ S` a preimage of `φφ'^{-1}`.

(iv) Let `ε: F -> Z` be a homomorphism, `e_i = ε(x_i)`, and let `γ_1,...,γ_m ∈ Z`. For `w ∈ F` let `c_w(T) = Σ_i γ_iD_i(w)(T) ∈ Z[T,T^{-1}]`, where `D_i(w)(T)` is the image of `D_i(w)` under the ring homomorphism `Z[F] -> Z[T,T^{-1}]`, `u ↦ T^{ε(u)}` for `u ∈ F`. We choose the `e_i` and `γ_i` such that

- `ε(w) ≠ 0` for `w ∈ W^* − F'`;
- `c_w(T) ≠ 0` for `w ∈ W^* ∩ F'`.

This is possible: for `w ∈ F' − F''` some `D_i(w)` has a nonzero image in `Z[F/F']`, by Magnus' theorem for `R = F'`. If `(e_1,...,e_m)` avoids finitely many hyperplanes of `Q^m`, then `ε` is different on the finitely many different elements of `F/F'` that occur in these images and nonzero on the images of `W^* − F'`. So some `D_i(w)(T) ≠ 0`. Then `(γ_1,...,γ_m)` has to avoid finitely many proper subspaces.

From `D_i(uv) = D_i(u) + uD_i(v)` we get

(4.1) `c_{uv}(T) = c_u(T) + T^{ε(u)}c_v(T)`.

For `u ∈ F''` we have `c_u = 0` and `ε(u) = 0`. So `c_w` and `ε(w)` depend only on the image of `w` in `Φ`, and we can write `c_φ`, `ε(φ)` for `φ ∈ Φ`.

(4.2) *If `φ ≠ φ'` are in `S` and `ε(φ) = ε(φ')`, then `c_φ ≠ c_{φ'}`.* Let `w ∈ W^*` be the preimage of `φφ'^{-1}`. `ε(w) = 0`, so `w ∈ F'` by (iv), and `c_w ≠ 0`. By (4.1) `c_φ = c_w + c_{φ'}`.

(v) Let `t` be the maximum of the numbers `|{φ ∈ S : ε(φ) = e}|`, `e ∈ Z`. Let `J` be an integer that is larger than `2|ε(φ)| + 1` for `φ ∈ S`, and larger than the difference of any two exponents that occur in the Laurent polynomials `c_φ`, `φ ∈ S`. Put `i_l = lJ`, `1 ≤ l ≤ t`.

### 4.2. The group C

Let `p` be a prime, `r` a prime with `r ≡ 1 mod p`, and `λ` an element of order `p` in the multiplicative group of the field `F_r`. Let

    C = ⟨a, b | a^r = 1, b^{p^2} = 1, bab^{-1} = a^λ⟩,

a group of order `rp^2`; `b^p` is central. *The elements of prime order of `C` are the nontrivial elements of `⟨a⟩` and `⟨b^p⟩`*: if `p` does not divide `e`, then `(a^xb^e)^p = a^{x(1+λ^e+...+λ^{(p−1)e})}b^{pe} = b^{pe} ≠ 1`, and this element has order `p`. If `p` divides `e`, then `a^x` and `b^e` commute.

Let `ψ: F -> C`, `ψ(x_i) = a^{γ_i}b^{e_i}`. By (4.1) and induction on the length of `w`,

(4.3) `ψ(w) = a^{c_w(λ)}b^{ε(w)}`.

There is a ring homomorphism `Z[ζ_p] -> F_r`, `ζ_p ↦ λ`. If finitely many nonzero Laurent polynomials `f ∈ Z[T,T^{-1}]` are given, then `f(ζ_p) ≠ 0` for all large `p`, because the minimal polynomial of `ζ_p` over `Q` has degree `p − 1`; and for fixed `p` we have `f(λ) ≠ 0` for all large `r`, because `r` does not divide the norm of `f(ζ_p)`. We say for this: `f(λ) ≠ 0` *for large `p` and `r`*; `r` is chosen after `p`. In particular, for large `p` and `r`

(4.4) `ψ(w) ≠ 1` for all `w ∈ W^*`:

if `w ∉ F'`, take `p > |ε(w)|`, so that `b^{ε(w)} ≠ 1`; if `w ∈ F'`, then `ε(w) = 0` and `c_w(λ) ≠ 0`.

### 4.3. The kernel K

Let `p > c`. Let `q` be a prime different from `p` and `r`, with `q > c` and `q > k_0`, and `k` a finite field of characteristic `q` that contains an element `ζ` of order `p` and an element `ω` of order `r`. Let `V` be the vector space over `k` with the basis `v_0,...,v_{p−1}`. We let `C` act on `V` by

    a v_i = ω^{λ^{-i}}v_i,   b v_i = v_{i+1} (0 ≤ i < p−1),   b v_{p−1} = ζv_0.

Then `b^p = ζ`. The relation `bab^{-1} = a^λ` holds: `bab^{-1}v_{i+1} = ω^{λ^{-i}}v_{i+1} = ω^{λ·λ^{-(i+1)}}v_{i+1}`, and similarly for `v_0`, since `λ^p = 1`.

Let `M = V ⊗ k^m`, with `C` acting on the first factor, and let `L` be the free nilpotent Lie algebra of class `c` over `k` on the vector space `M`, `L = L_1 ⊕ ... ⊕ L_c`, `L_1 = M`. `C` acts on `L` by automorphisms. As `q > c`, the Baker–Campbell–Hausdorff formula makes `L` a finite group `K` (Lazard correspondence), nilpotent of class at most `c`, and `C` acts on it by automorphisms. The fixed points of an element of `C` in `K` and in `L` are the same.

*For large `r` every nontrivial element of `C` acts on `K` without nontrivial fixed points.* It is enough to show this for elements of prime order. A generator of `⟨b^p⟩` acts on `L_j` as multiplication by a power `ζ^{xj}` with `x` prime to `p`, and `ζ^{xj} ≠ 1` for `1 ≤ j ≤ c < p`. A generator `a^x` of `⟨a⟩` acts on `L_j` diagonalisably, with eigenvalues `ω^{xy}`, `y = λ^{-n_1} + ... + λ^{-n_j}`. The sum `ζ_p^{-n_1} + ... + ζ_p^{-n_j}` is not 0 for `1 ≤ j < p`, because a vanishing sum of `p`-th roots of unity contains all of them equally often. So for large `r`, `y ≠ 0` in `F_r` for all these finitely many sums. This condition does not depend on `ω`, `k` and `q`.

So `Γ = K ⋊ C` is a finite Frobenius group with complement `C` and kernel `K`.

### 4.4. The homomorphism θ

Let `v ∈ V`, let `ε_1,...,ε_m` be the standard basis of `k^m`, `u_i = v ⊗ ε_i ∈ M ⊂ K`, and

    θ: F -> Γ,   θ(x_i) = u_iψ(x_i).

`θ(w) ≡ ψ(w)` modulo `K`. By (4.4) `θ(w) ∉ K` for `w ∈ W − F''`, in particular `θ(h) ∉ K`. It remains to show that `θ(w) ≠ 1` for `w ∈ W ∩ F''`, for large `p`, `r`, `q` and a suitable `v`.

Write `θ(w) = κ(w)ψ(w)` with `κ(w) ∈ K`. Then `κ(uw) = κ(u)·ψ(u)κ(w)ψ(u)^{-1}`. In `K/[K,K] = M` this says `κ(uw) = κ(u) + ψ(u)κ(w)`, so modulo `[K,K]`

(4.5) `κ(w) ≡ Σ_i ψ(D_i(w))u_i = Σ_i ψ(D_i(w))v ⊗ ε_i`.

As `C'' = 1`, `ψ` factors through `Φ`, and `θ(r_j) = κ(r_j) ∈ K`.

**Lemma 3.** For all large `p`, then all large `r`, and then all `q` outside a finite set that depends on `p` and `r`, there is `v ∈ V` such that the vectors `ψ(φ)v`, `φ ∈ S`, are linearly independent.

*Proof.* Let `p > (t+2)J`, `i_l = lJ` and `v = v_{i_1} + ... + v_{i_t}`. For `φ ∈ S` and `e = ε(φ)` we have `0 ≤ i_l + e < p`, so by (4.3)

    ψ(φ)v = Σ_l ω^{c_φ(λ)λ^{-(i_l+e)}} v_{i_l+e}.

By the choice of `J` the basis vectors `v_{i_l+e}` are different for different pairs `(l,e)`. So it is enough to show for every `e`: if `φ_1,...,φ_τ` are the elements of `S` with `ε(φ_j) = e`, `τ ≤ t`, then the matrix `(ω^{c_{φ_j}(λ)λ^{-(i_l+e)}})`, `1 ≤ j, l ≤ τ`, has nonzero determinant. The determinant is `Σ_σ sgn(σ)ω^{E_σ(λ)}`, where `σ` runs through the permutations of `{1,...,τ}` and

    E_σ(T) = Σ_l c_{φ_{σ(l)}}(T)T^{-(i_l+e)}.

Let `σ ≠ id`. Then `E_σ − E_id = Σ_l (c_{φ_{σ(l)}} − c_{φ_l})T^{-(i_l+e)}`. By (4.2) some summand is not 0, and by the choice of `J` the exponents that occur in the summands for different `l` are in disjoint intervals. So `E_σ ≠ E_id`, and for large `p` and `r` `E_σ(λ) ≠ E_id(λ)` in `F_r` for all `σ ≠ id`. Let also `r > t!`. Let `ω_0` be a primitive complex `r`-th root of unity. In the sum `Σ_σ sgn(σ)ω_0^{E_σ(λ)}` the root `ω_0^{E_id(λ)}` has the coefficient 1, and some `r`-th root of unity has the coefficient 0, because there are fewer than `r` summands. As the only linear relation between the `r`-th roots of unity over `Q` is that their sum is 0, the sum is a nonzero element of `Z[ω_0]`. So for all primes `q` outside a finite set its image under any ring homomorphism `Z[ω_0] -> k`, `ω_0 ↦ ω`, is not 0. ∎

Let `p`, `r`, `q` and `v` be as in Lemma 3, and `q` such that the `d_j` are linearly independent modulo `q`. By (4.5) the image of `θ(r_j)` in `M` is the image `m_j` of `d_j` under the map `k[S]^m = k[S] ⊗ k^m -> V ⊗ k^m`, `φ ⊗ ε_i ↦ ψ(φ)v ⊗ ε_i`, which is injective by Lemma 3. So `m_1,...,m_s` are linearly independent over `k`; the `d_j` are linearly independent over `k`, as they are over the prime field.

*So `θ(w) ≠ 1` for `w ∈ W ∩ F''`.* Extend `m_1,...,m_s` to a basis of `M`. The linear map of `M` to `L` that maps `m_j` to `θ(r_j)` for `j ≤ s` and fixes the other basis vectors extends to an endomorphism `α` of the Lie algebra `L`. It induces the identity on `L/[L,L]`, so it is an automorphism, since `L` is nilpotent and finite-dimensional. It is also an automorphism of the group `K`. So it is enough to show that `m_1,...,m_s ∈ K` do not satisfy the relation `w`. Let `A` be the free associative algebra over `k` on a basis of `M` that contains the `m_j`, modulo the products of more than `c` factors. `L` embeds in `A`, and `y ↦ exp(y) = Σ_{l ≤ c} y^l/l!` is an injective homomorphism of the group `K` to the group of units of `A`, since `q > c`. Let `w = r_{j_1}^{k_1}...r_{j_l}^{k_l}` be the reduced word, `l ≥ 1`, `k_i ≠ 0`, `j_i ≠ j_{i+1}`. In `exp(k_1m_{j_1})...exp(k_lm_{j_l})` the monomial `m_{j_1}m_{j_2}...m_{j_l}` has the coefficient `k_1k_2...k_l`, because consecutive factors are different (Magnus). It is not 0 in `k`, since `q > k_0`, and the monomial is not 0 in `A`, since `l ≤ c`. So the product is not 1. ∎

This proves Proposition 2 and Theorem 2.

## 5. Two fixed points

**Theorem 3.** `PSL_2(Z)` contains free groups of every finite rank; so let `F ≤ PSL_2(Z)`. For every finite set `W ⊂ F − 1` and all large primes `ℓ` the reduction `θ: F -> PSL_2(F_ℓ)` is not trivial on the elements of `W`. Let `H = ⟨h⟩` be malnormal in `F`. `θ(h)` fixes a point `ξ` of the projective line over the field `k` with `ℓ^2` elements. The action of `PSL_2(k)` on this line is faithful and transitive, and every nontrivial element has at most two fixed points. Let `C_W` be the stabiliser of `ξ` in `θ(F)`. As in Section 3 we take an increasing sequence of sets `W` with union `F − 1`, and pass to a subsequence such that for every `w ∈ F` either `θ(w) ∈ C_W` for almost all members of the sequence, or `θ(w) ∉ C_W` for almost all. Let `H_∞` be the subgroup of the elements of the first kind. The stabilisers of points in `PSL_2(k)` are metabelian, so `H_∞'' = 1`, and `H_∞` is a metabelian free group, so it is cyclic. It contains `h`, and `⟨h⟩` is a maximal cyclic subgroup. So `H_∞ = H`. The pair `(F,H)` is the limit of the pairs `(θ(F),C_W)`, and `θ(F)/C_W` is the orbit of `ξ`. ∎

**The elements `[x,y]` and `[[x,y],[x,y^2]]`.** A commutator `≠ 1` in a free group is not a proper power (Schützenberger, C. R. Acad. Sci. Paris 248 (1959)), so both generate maximal cyclic subgroups, which are malnormal. (The second commutator is not trivial: `[x,y^2] = [x,y]·y[x,y]y^{-1}`, and the elements `[x,y]` and `y[x,y]y^{-1}` of `F'` are linearly independent in `F'/F''`; so `[x,y]` and `[x,y^2]` are not powers of a common element.) `F/F''` is torsion-free, since `F/F'` and `F'/F''` are free abelian; so `⟨h⟩ ∩ F'' = 1` if `h ∉ F''`. `[x,y] ∉ F''`, as `F'/F''` is a nontrivial `Z[F/F']`-module generated by the images of the commutators of basis elements; for rank 2 this is the image of `[x,y]`, and for higher rank map the other basis elements to 1.

## 6. The other examples

*Free products.* `A` is malnormal in `A * B`, as one sees on the Bass–Serre tree, whose edges have trivial stabilisers. If `(A * B, A)` is a limit of finite Frobenius pairs, then `A * B` is virtually soluble by Theorem 1 (c). A free product of nontrivial groups that is not infinite dihedral contains a non-abelian free group. The infinite dihedral group with a subgroup of order 2 is the limit of the dihedral groups of order `2n`, `n` odd, with a subgroup of order 2, and these are Frobenius pairs.

*Knots.* For the question when `P_K` is malnormal see de la Harpe–Weber, *On malnormal peripheral subgroups of the fundamental group of a 3-manifold* (arXiv:1104.3062); for hyperbolic knots it is, because `P_K` is the stabiliser of a cusp in a torsion-free Kleinian group. Let `Σ` be a Seifert surface. A loop on `Σ` has linking number 0 with `K` after pushing it off `Σ`, so the image of `π_1(Σ)` is in `G_K'`. The longitude is the boundary of `Σ`, so it is a product of commutators of elements of `π_1(Σ)`, and lies in `G_K''`. For a nontrivial knot it is not trivial in `G_K` (Dehn's lemma). `G_K` is torsion-free. So `P_K ∩ G_K'' ≠ 1`, and Theorem 1 (a) shows that `(G_K,P_K)` is not a limit of finite Frobenius pairs.

Let `K` be hyperbolic. `G_K` is a discrete subgroup of `PSL_2(C)` with finite covolume, and it lifts to `SL_2(C)` (Culler, Adv. Math. 59 (1986)). We may assume that `P_K` is the stabiliser of the point `∞`. All matrix entries of a lift are in a finitely generated subring `R` of `C`. Let `g_1, g_2,...` be the nontrivial elements of `G_K`. For `g ∉ P_K` the entry in the lower left corner is not 0; for `g ∈ P_K − 1` the entry in the upper right corner is not 0. For every `n` there is a maximal ideal of `R` that does not contain these entries for `g_1,...,g_n`; its residue field `k_n` is finite. So `g_1,...,g_n` have nontrivial images in `PSL_2(k_n)`, and among them exactly the elements of `P_K` are mapped to the stabiliser of `∞`. So `(G_K,P_K)` is the limit of the images of `G_K` in `PSL_2(k_n)` with the stabilisers of `∞` in them; the action on the orbit of `∞` has at most two fixed points for every nontrivial element. ∎

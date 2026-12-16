---
rg: 2
id: sofic-discrete-quantum-groups-proof
kind: route
title: "Magic unitaries turn traces into positive contractions, whose fixed vectors decide everything; sparse rows give an honest action on a classical space"
target: sofic-discrete-quantum-groups
requires:
  - twisted-symmetric-groups-not-quantum-permutation
---

## 0. Conventions

`O = C[𝚪]`, coproduct `Δ`, counit `ε`, antipode `S`, `S² = id`. For a finite-dimensional unitary representation `u ∈ B(H_u)⊗O` of the dual compact quantum group and a state `φ` on `O` put `T_φ(u) = (id⊗φ)(u) ∈ B(H_u)`. As `(id⊗Δ)(u) = u_{12}u_{13}`, `T_{φ⋆ψ}(u) = T_φ(u)T_ψ(u)` for `φ⋆ψ = (φ⊗ψ)Δ`. `T_h(u)` is the projection onto the fixed vectors; `T_h(u^x) = 0` for `x ≠ 1`. A sequence of states converges pointwise iff all `T(u^x)` converge.

A *magic unitary* of size `n` over `M_d` is `P = (P_{ij}) ∈ M_n(M_d)` with projections `P_{ij}`, `Σ_iP_{ij} = 1 = Σ_jP_{ij}`. The projections in one row are pairwise orthogonal, their ranks add up to `d`; so **each row and each column has at most `d` nonzero entries**. If `P, Q` are magic over `M_d, M_e` and of the same size, so are:

(1) `WPW^* = (WP_{ij}W^*)`, `W ∈ U(d)`; `P⊕Q = (P_{ij}⊕Q_{ij})` over `M_{d+e}`; the *tensor product* `P ⊤ Q = (Σ_k P_{ik}⊗Q_{kj})` over `M_d⊗M_e`; the amplification `P⊗1_m`.

For the third: `(P_{ik}⊗Q_{kj})(P_{il}⊗Q_{lj}) = δ_{kl}P_{ik}⊗Q_{kj}`, so the sum is a projection, and the row and column sums are 1.

Norm: for `X = (X_{ij}) ∈ M_n(B(K,K'))` let `‖X‖_2² = (1/n)Σ_{ij} Tr(X_{ij}^*X_{ij})`; for fixed `K,K'` this is equivalent to the 2-norm in the ultraproduct.

**Lemma 0 (finite form).** `φ ∈ PT(𝚪)` iff for every finite set `E ∋ 1` of irreducible representations and `δ > 0` there are `n` and magic unitaries `P^x ∈ M_n(M_{d_x})`, `x ∈ E`, `P^1 = 1`, with `‖(1/n)Σ_iP^x_{ii} - T_φ(u^x)‖ < δ` and `‖(V⊗1)P^z - (P^x⊤P^y)(V⊗1)‖_2 < δ` for `x,y,z ∈ E` and `V` in a fixed orthonormal basis of `Mor(z, x⊗y)`. So `PT(𝚪)` is closed under pointwise limits. It is convex and contains `ε`.

*Proof.* If `π` is a permutation model, `u^x_{13}u^y_{23}(V⊗1) = (V⊗1)u^z` gives the conditions for representing sequences. Conversely, take `P^x` for `E = E_k`, `δ = 1/k`, `E_k` exhausting, and let `π` be the linear map with `(id⊗π)(u^x) = [P^x]`. From `u^x_{13}u^y_{23} = Σ_{z,V}(V⊗1)u^z(V^*⊗1)` and `ΣVV^* = 1` we get that `π` is multiplicative; it is unital. `[P^x]` is unitary, and `(id⊗S)(u^x)` is the inverse of `u^x`, so `(id⊗π)((id⊗S)u^x) = [P^x]^*`; as `S(u^x_{rs}) = (u^x_{sr})^*`, `π` is a *-map. `P^x = 1` for all `x` is a model with trace `ε`. Convex combinations with rational coefficients come from block diagonal sums of amplifications: from sizes `n, m` and natural numbers `a, b` one gets the size `anm + bnm` and the trace `(aφ + bψ)/(a+b)`; use closedness. ∎

**Lemma 1.** For `φ ∈ PT(𝚪)` and every `u`: `0 <= T_φ(u) <= 1`.

*Proof.* For `u = u^x` it is a limit of `(1/n)Σ_iP_{ii}`. In general `u = W(⊕u^{x_i})W^*`. ∎

**The remark on one model.** `(Tr⊗π)(u^x) = π(χ_x)` is represented by the matrix `N = (Tr P_{ij})` of nonnegative integers with row sums `d_x`. So `φ(χ_xχ_x^*) = lim (1/n)Σ_{ij}N_{ij}² >= lim (1/n)Σ_{ij}N_{ij} = d_x`.

## 1. Theorem 1

(iii) ⇒ (i) is clear. (i) ⇒ (ii): if `ξ` is fixed by `T_φ(u^x)` for all `φ ∈ PT(𝚪)`, then also for all products and limits, so `T_h(u^x)ξ = ξ`, so `x = 1`. (ii) ⇒ (iii): fix `x ≠ 1`. The subspaces `ker(1 - T_φ(u^x))`, `φ ∈ PT(𝚪)`, have intersection 0, so finitely many of them, for `φ_1,...,φ_m`, have. Let `φ_x = (1/m)Σφ_i ∈ PT(𝚪)`. As the `T` are positive contractions, a vector fixed by the mean is fixed by all; so 1 is not an eigenvalue of `T_{φ_x}(u^x)`. Enumerate the nontrivial irreducible representations as `x_1, x_2, ...` and let `φ = Σ2^{-k}φ_{x_k}` (completed with `ε` if there are finitely many); `φ ∈ PT(𝚪)`, and by the same argument 1 is not an eigenvalue of any `T_φ(u^x)`, `x ≠ 1`. So `‖T_φ(u^x)‖ < 1`, `T_φ(u^x)^N -> 0 = T_h(u^x)`, and `φ^{⋆N} -> h`. ∎

We call such a `φ` *strict*: `φ ∈ PT(𝚪)`, `‖T_φ(u^x)‖ < 1` for all `x ≠ 1`.

## 2. Theorem 2, items 1 to 6

*Item 1.* For a group `Γ` magic unitaries over `C` are permutation matrices. A sofic group has a model with trace `h`. Conversely let `φ` be strict. `φ^{⋆N}` is the pointwise power `φ^N`, which is in `PT` (tensor powers of permutations), and `PT` is closed, so `h ∈ PT(Γ)`, which says that `Γ` is sofic.

*Item 2.* The irreducible representations of a quantum subgroup are some of those of `𝚪`, so restriction maps `PT(𝚪)` to `PT` of the subgroup; use Theorem 1(ii).

*Item 3.* Traces of the form `tr_U∘π` with any `π` are the Connes embeddable traces on `O`; this set is closed under convolution (arXiv:1412.7788, lemma `lemma:convolution`) and, being described by finitely many approximate matrix moments at a time, under pointwise limits. So `h` is Connes embeddable.

*Item 5.* Let `ρ_i: O -> O_i` be the restriction maps to the closed quantum subgroups; topological generation means that `∩_i Fix(ρ_i(u)) = Fix(u)` for all `u`. (Some papers define it by the absence of a proper quotient Hopf *-algebra of `O` through which all `ρ_i` factor; the two are equivalent, see arXiv:1412.7788, Proposition `proposition:Haar`, and arXiv:1808.08611, Lemma `le.alt-top-gen`.) As everywhere on this page, `𝚪` is countable; that it is of Kac type follows from the same property of the subgroups, as the positive matrix that implements `S²` on `u^x` commutes with all `ρ_i(u^x)` and so is a scalar. If `φ ∈ PT` for the dual of the `i`-th subgroup, then `φρ_i ∈ PT(𝚪)`: `ρ_i(u^x) = W(⊕u^{y_l})W^*`, and `W(⊕P^{y_l})W^*` is magic by (1). Let `ξ` be fixed by all `T_φ(u^x)`, `φ ∈ PT(𝚪)`. With strict `φ_i` for the subgroups and their convolution powers we see that `ξ` is fixed by the projection onto `Fix(ρ_i(u^x))`, for all `i`. So `ξ ∈ Fix(u^x)`, and `ξ = 0` if `x ≠ 1`.

*Item 4, direct products.* The irreducible representations are the `u^x_{13}u^y_{24}`. From strict `φ, ψ` with models `P, Q` of sizes `n, m` take `(P^x_{ik}⊗Q^y_{jl})` of size `nm`. This is magic, and its `T` is `T_φ(u^x)⊗T_ψ(u^y)`, of norm less than 1 unless `x = y = 1`.

*Item 4, free products.* `C[𝚪_1*𝚪_2] = O_1*O_2`, and the nontrivial irreducible representations are the tensor products `u^{x_1}⊤u^{x_2}⊤...⊤u^{x_m}`, `m >= 1`, of nontrivial irreducible representations taken alternately from `𝚪_1` and `𝚪_2` (Wang). Any two permutation models of `𝚪_1` and `𝚪_2` in the same ultraproduct define a *-homomorphism of `O_1*O_2`, and it is a permutation model, since tensor products of magic unitaries are magic. Take strict `φ_1, φ_2` with models given by magic unitaries `P^x` (`x` from `𝚪_1`) and `Q^y` (`y` from `𝚪_2`) of the same size `n = n_k -> ∞` (amplify). For a permutation `s` of `{1..n}` replace `Q^y_{ij}` by `Q^y_{s(i)s(j)}`. Fix `x_1,...,x_m` and a unit vector `ξ ∈ K = C^{d_1}⊗...⊗C^{d_m}`. Let `R_{ij}` be the entries of `P^{x_1}⊤Q^{x_2}_s⊤P^{x_3}⊤...` (or beginning with `Q`). Then

`1 - ⟨(1/n)Σ_iR_{ii}ξ,ξ⟩ = (1/n)Σ_{i ≠ j}⟨R_{ij}ξ,ξ⟩ >= (1/n)Σ' ⟨(P^{x_1}_{i_0i_1}⊗Q^{x_2}_{s(i_1)s(i_2)}⊗P^{x_3}_{i_2i_3}⊗...)ξ,ξ⟩`,

`Σ'` over all `(i_0,...,i_m)` with pairwise distinct entries. We take the mean over all `s`. Let there be `a` factors `P` and `b` factors `Q`, `a + b = m`. The factors `P` use `a` disjoint pairs of the indices, the factors `Q` use `b` disjoint pairs. For distinct indices the values of `s` on the `2b` indices in the pairs of `Q` are a uniformly random tuple of distinct points. Hence the mean of the `Q` part does not depend on the indices and is

`(n(n-1)...(n-2b+1))^{-1} Σ_{distinct j} ⊗ Q_{j j'} = n^{-2b}(n^b ⊗_Q A_l + O(n^{b-1}))`,  `A_l = 1 - (1/n)Σ_iQ^{x_l}_{ii}`,

because `Σ_{j ≠ j'}Q_{jj'} = nA_l`, and because by the sparsity of rows and columns the number of nonzero terms in which two of the pairs meet is `O(n^{b-1})`. In the same way the sum of the `P` part over distinct indices is `n^a⊗_P A_l + O(n^{a-1})` for the `2a` indices in its pairs, and the other `m+1-2a` indices give a factor `n^{m+1-2a}(1+O(1/n))`. The exponents add up to `-1 + a + (m+1-2a) - 2b + b = 0`. So the mean over `s` of the right side is `⟨(A_1⊗...⊗A_m)ξ,ξ⟩ + O(1/n)`. In the limit `A_l -> 1 - T(u^{x_l})`, which is positive and invertible as the traces are strict; so the limit is at least some `c > 0` independent of `ξ`. For each `k` choose `s = s_k` such that the value is at least the mean. The resulting model has a trace `φ` with `⟨T_φ(u)ξ,ξ⟩ <= 1 - c` for `u = u^{x_1}⊤...⊤u^{x_m}`. Theorem 1(ii) applies.

*Item 6.* Let `K` be a compact group. A vector fixed by all closed subgroups `\bar{⟨k⟩}`, `k ∈ K`, is fixed by `K`; these are abelian, their duals are abelian discrete groups, hence sofic; use item 5. `O_N^+` is topologically generated by `O_N` and the dual of `(Z/2)^{*N}`, `U_N^+` by `U_N` and the dual of the free group `F_N`, for `N >= 2` (arXiv:1904.03974); free products of cyclic groups are sofic. `S_N^+ = S_N` for `N <= 3`. `S_4` is maximal in `S_4^+` (arXiv:math/0703118, at the end); the dual of `Z/2 * Z/2` is a quantum subgroup of `S_4^+` (two blocks of size 2), not contained in `S_4` as its algebra is not commutative; so the two generate `S_4^+`. For `N >= 5` `S_N^+` is topologically generated by `S_N` and `S_{N-1}^+` (arXiv:1808.08611). ∎

## 3. The action on a classical space: item 7

Let `π` be a permutation model with magic unitaries `P^{x,k}` and trace `φ`, and `D = ∏_U ℓ^∞_{n_k}` the tracial ultraproduct of the diagonal algebras: a commutative von Neumann algebra with a faithful normal trace `τ`. We take `P^{1,k} = 1`, so that `α_1 = id` below. For `f = [f^k] ∈ D` put `α_x(f) = [(Σ_jP^{x,k}_{ij}f^k_j)_i] ∈ M_{d_x}⊗D`.

**Lemma 2.** `α = (α_x)_x: D -> ℓ^∞(𝚪)\bar⊗D = ∏_x M_{d_x}\bar⊗D` is a trace preserving action of `𝚪`.

*Proof.* As the projections in a row are orthogonal with sum 1, `f ↦ (Σ_jP_{ij}f_j)_i` is a unital *-homomorphism on `ℓ^∞_n`. As the columns add up to 1, `(id⊗τ)α_x(f) = τ(f)1`; so `α_x` is well defined on the ultraproduct, injective and normal. The coaction identity says that for all `V ∈ Mor(z,x⊗y)`

`(V⊗1)α_z(f) = ((α_x ⊤ α_y)(f))(V⊗1)`,  `(α_x⊤α_y)(f)_i = Σ_{j,l}P^x_{ij}⊗P^y_{jl}f_l`,

where `α_x⊤α_y` is `α_y` followed by `α_x` on the leg `D`; this is the identity `(α⊗id)α = (id⊗\hatΔ)α` if one writes `α` as a map `D -> D\bar⊗ℓ^∞(𝚪)`, as we do in section 4. The difference of the two sides is `(Σ_lX_{il}f_l)_i` with `X = (V⊗1)P^z - (P^x⊤P^y)(V⊗1)`, and `‖X‖_2 -> 0`. For a general matrix this would not suffice. But each row of `X` has at most `c = d_z + d_xd_y` nonzero entries, so by Cauchy–Schwarz `(1/n)Σ_i‖Σ_lX_{il}f_l‖_2² <= c‖f‖_∞²‖X‖_2² -> 0`. ∎

**Lemma 3.** For a unit vector `ξ ∈ C^{d_x}`: `T_φ(u^x)ξ = ξ` iff `α_x(f)(ξ⊗1) = ξ⊗f` for all `f ∈ D`.

*Proof.* For signs `f ∈ {1,-1}^n`, chosen independently and uniformly, the mean of `(1/n)Σ_i‖Σ_jP_{ij}f_jξ - f_iξ‖²` is `(1/n)Σ_i(Σ_{j≠i}‖P_{ij}ξ‖² + ‖P_{ii}ξ-ξ‖²) = 2 - 2⟨(1/n)Σ_iP_{ii}ξ,ξ⟩`, since the two terms in the bracket are both `1 - ⟨P_{ii}ξ,ξ⟩`. If the second condition holds, choose for each `k` signs for which the value is at least the mean; the limit is 0, so `⟨T_φ(u^x)ξ,ξ⟩ = 1`, and `T_φ(u^x)ξ = ξ` by Lemma 1. If the first holds and `|f_j| <= 1`, then `Σ_jP_{ij}f_jξ - f_iξ = Σ_{j≠i}(f_j-f_i)P_{ij}ξ`, so by orthogonality in the rows `(1/n)Σ_i‖Σ_jP_{ij}f_jξ - f_iξ‖² <= (4/n)Σ_iΣ_{j≠i}‖P_{ij}ξ‖² = 4(1 - ⟨(1/n)Σ_iP_{ii}ξ,ξ⟩)`, which tends to 0. ∎

An action is called *faithful* if `x = 1` is the only irreducible representation for which there is a `ξ ≠ 0` with `α_x(f)(ξ⊗1) = ξ⊗f` for all `f`. For a strict `φ` the action is faithful by Lemma 3. `D` can be replaced by a separable invariant subalgebra: for each `x` finitely many `f` suffice to exclude all `ξ`, since the subspaces of those `ξ` that satisfy the condition for given `f` have intersection 0 in a finite-dimensional space; take the von Neumann algebra generated by these countably many `f` and all their images under the slices of `α`. This proves item 7. ∎

## 4. Finite quantum groups: item 8

Let `𝚪` be finite, `L = ℓ^∞(𝚪) = ⊕M_{d_x}` with coproduct `\hatΔ` and counit `\hatε`, the projection onto the component `x = 1`; let `p_1` be the unit of this component.

*If.* Let `v = (v_{ij}) ∈ M_m(L)` be a magic unitary with `\hatΔ(v_{ij}) = Σ_kv_{ik}⊗v_{kj}` whose entries generate `L`. The components `P^x ∈ M_m(M_{d_x})` of `v` are magic and satisfy the relations of Lemma 0 exactly, because `(π_x⊗π_y)\hatΔ(a)V = Vπ_z(a)` for `a ∈ L`. Let `φ` be the trace of this model, and `T_φ(u^x)ξ = ξ`, `‖ξ‖ = 1`. Then `v^x_{ii}ξ = ξ` for all `i`, hence `v^x_{ij}ξ = 0` for `j ≠ i`. So `aξ = \hatε(a)ξ` for the generators `a = v_{ij}`, and for all `a ∈ L`. For `a = p_1` this gives `x = 1`. Now use Theorem 1.

*Only if.* By item 7 there is a faithful action `α: D -> D⊗L` on a commutative von Neumann algebra. For a character `ω` of the C*-algebra `D` let `C_ω = (ω⊗id)α(D)`. This is a commutative *-subalgebra of `L`, being the image of a *-homomorphism, and from `(id⊗\hatΔ)α = (α⊗id)α` we get `\hatΔ(C_ω) ⊂ C_ω⊗L`. So `C_ω ≅ C^m`, and with its minimal projections `δ_j` and `\hatΔ(δ_j) = Σ_iδ_i⊗v_{ij}` one gets a magic unitary `v` with `\hatΔ(v_{ij}) = Σv_{ik}⊗v_{kj}` (as for every action on a finite set) and `δ_j = Σ_i\hatε(δ_i)v_{ij}`. The sum of all `C_ω` is a finite-dimensional space, so finitely many `ω` suffice for it; let `L'` be the algebra generated by the entries of the corresponding `v`. It is a Hopf *-subalgebra of `L` and, by the block diagonal sum of the `v`, a quotient of some `A_s(m)`. As characters separate the points of `D`, `α(D) ⊂ D⊗L'`.

Suppose `L' ≠ L`. Let `q` be the Haar projection of the finite-dimensional Hopf C*-algebra `L'`: `aq = \hatε(a)q` for `a ∈ L'`, `\hatε(q) = 1`. If `q` were 0 in all components `x ≠ 1`, then `q = p_1 ∈ L'`. But the component of `\hatΔ(p_1)` in `M_{d_x}⊗M_{d_{\bar x}}` is the projection onto the invariant vector of `x⊗\bar x`, a vector of full rank, whose slices span `M_{d_x}`; so `\hatΔ(p_1) ∈ L'⊗L'` would give `L' = L`. So there are `x ≠ 1` and `0 ≠ ξ ∈ qC^{d_x}`, and `aξ = \hatε(a)ξ` for `a ∈ L'`. Then, with the leg `M_{d_x}` written first as in section 3, `α_x(f)(ξ⊗1) = ξ⊗(id⊗\hatε)α(f) = ξ⊗f` for all `f`, against faithfulness. So `L = L'`. ∎

## 5. Theorem 3 and the wider version

The quantum group of dimension 24 is not a quantum permutation group (arXiv:1104.1400, Theorem `s5`), the twisted `A_n`, `n >= 7`, have no nontrivial action on a finite set (`twisted-symmetric-groups-not-quantum-permutation`); use item 8.

**Lemma 4.** *Let `G` be a countable group, `A_7 ≅ B ⊂ G`, `N` the normal closure of `B`, `A ⊂ B` the regular Klein four-group on four of the seven points. Then (H1) and (H2) of that page hold for `A ⊂ G`, and `N` is also the normal closure of `A`.*

*Proof.* `B` is simple, so the normal closure of `A` contains `B`. (H1): a homomorphism `N -> SO(3)` is trivial on `B`, because `A_7` is simple and not isomorphic to a subgroup of `SO(3)`; so it is not injective on `A`. (H2): let `S` meet every conjugate of `A` in `G` nontrivially. For `g ∈ G` the group `S∩gBg^{-1}` meets all conjugates of `gAg^{-1}` in `gBg^{-1} ≅ A_7` nontrivially, that is, it contains a double transposition on each four-element set. By Lemma 3 of the proof there, for 7 points, `S ⊃ gBg^{-1}`. So `S ⊃ N ⊃ A`. ∎

By Theorem A there, every action of the twisted `G` on a probability space comes from `G/N`.

Let `G = PSL_7(Q)`. It contains `A_7` as permutation matrices, is simple, not amenable, and linear, so its finitely generated subgroups are residually finite; so `G` is sofic, and `L(G)` embeds into a matrix ultraproduct. The twist `𝚪` has the algebra and the trace of `C[G]` (Lemma 0 there), so it is hyperlinear. It is not amenable, because the counit, the trivial character of `G`, is not bounded on `C*_r(G)`. Quotients of `𝚪` are given by normal subgroups of `G` (as in the proof of part 4 there), so there is none except 1 and `𝚪`. All its actions on probability spaces are trivial; by Lemmas 2 and 3 (`D` with `τ` is the `L^∞` of a probability space) `T_φ(u^x) = 1` for all `φ ∈ PT(𝚪)` and all `x`: `PT(𝚪) = {ε}`. So `𝚪` is not sofic. The only amenable quotient is 1, which gives `ε` again, so `𝚪` is not sofic in the wider sense.

*The wider version.* Let `PT'(𝚪)` be `PT(𝚪)` with all `h_Λ∘q`, `q: C[𝚪] -> C[Λ]` a quotient with `Λ` amenable of Kac type. `T_{h_Λ∘q}(u)` is a projection, so for all `φ ∈ PT'(𝚪)` the `T_φ(u)` are positive contractions. This gives the criterion: `𝚪` is sofic in the wider sense iff for `x ≠ 1` no `ξ ≠ 0` is fixed by all `T_φ(u^x)`, `φ ∈ PT'(𝚪)`. Necessity is as in Theorem 1. For sufficiency let `X` be a finite set of `x ≠ 1`. There are `φ_1,...,φ_m ∈ PT'(𝚪)` such that for each `x ∈ X` the `T_i = T_{φ_i}(u^x)` have no common fixed vector. If `‖T_1...T_mξ‖ = ‖ξ‖`, then `‖T_mξ‖ = ‖ξ‖`, so `T_mξ = ξ`, as `T_m` is a positive contraction; and so on; so `ξ = 0`. Hence `‖T_1...T_m‖ < 1`, and the convolution powers of `φ_1⋆...⋆φ_m` converge to 0 = `T_h(u^x)` at all `x ∈ X`. Now let `X` grow.

Item 1: for a group `Γ`, `Λ` is a quotient group, amenable, so sofic, and `h_Λ∘q ∈ PT(Γ)`. Item 2: the image of a quantum subgroup of `𝚪` in `Λ` is a quantum subgroup of `Λ`, so amenable, and `h_Λ` restricts to its Haar trace. Item 3: `L(Λ)` is hyperfinite (arXiv:1412.7788, lemma `lemma:coamenable`), so `h_Λ∘q` is Connes embeddable. Item 5 is proved as before with the criterion, since a quotient of the dual of a closed quantum subgroup is a quotient of `𝚪`, so that `φ ∈ PT'` for the subgroup gives `φρ_i ∈ PT'(𝚪)`. Every amenable `𝚪` of Kac type is sofic in the wider sense, with `q = id`. ∎

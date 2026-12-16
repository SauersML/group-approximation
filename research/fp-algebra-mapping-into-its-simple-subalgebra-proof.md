---
rg: 2
id: fp-algebra-mapping-into-its-simple-subalgebra-proof
kind: route
title: Take contracted monoid algebras of the mutually encoding monoid pair and cut by an idempotent of the partial affine monoid that splits into two copies of itself
target: fp-algebra-mapping-into-its-simple-subalgebra
requires:
  - mutually-encoding-monoid-pairs-exist
---

Take `K, H, P, T, κ, c, z` from `mutually-encoding-monoid-pairs-exist` for `G`. For a monoid `M` with zero `0_M ≠ 1` let
`k_0[M]` be the contracted algebra: its basis is `M \ {0_M}`, and products equal to `0_M` are the vector `0`. Put
`A_0 = k_0[H]` and `B = k_0[K]`. Both are nonzero, because `1_H ≠ ζ` and `1_K ≠ Ω`.

**1. `B` is finitely presented.** We may take a finite monoid presentation of `K` in which `Ω` is a letter. Take the
same generators for a unital algebra, the relation `u - v = 0` for each monoid relation `u = v`, and `Ω = 0`. The relations
`u - v = 0` present `k[K]`, since the span of all differences of words equal in `K` is the ideal they generate. Then
`Ω = 0` removes the line spanned by the absorbing element `Ω`.

**2. `A_0` is simple.** Let `0 ≠ a = Σ_(j=1)^d λ_j h_j`, with distinct nonzero `h_j ∈ H` and `λ_j ≠ 0`. By selectors
there are `L, R ∈ H` with `L a R = λ_1 1`. So every nonzero ideal contains `1`.

**3. The embedding `i : A_0 -> B`.** Put `i(h) = c(h) - c(ζ)` for `h ∈ H \ {ζ}` and extend linearly. Since `c` is
multiplicative, `c(h)c(ζ) = c(ζ)c(h) = c(ζ)` and `c(ζ)² = c(ζ)`. So
`i(h)i(h') = c(hh') - c(ζ)`, which is `i(hh')` if `hh' ≠ ζ`, and `0` if `hh' = ζ`. So `i` is an algebra homomorphism. The
elements `c(h)`, `h ∈ H`, are distinct basis elements of `B`, different from `1_K` (and from `Ω`). So the coefficient of
`c(h)` in `i(a)`, `h ≠ ζ`, is that of `h` in `a`, and `i` is injective. Put `A = i(A_0)` and `e = i(1) = c(1) - c(ζ)`. Then
`e` is the identity of `A`. No element of `A` has a nonzero coefficient at `1_K`, so `1_B ∉ A`. By 2., `A` is simple. The
composite `G -> H^× -> A_0^× -> A^×` is injective. This proves item 1 of the claim.

**4. The embedding `ρ : B ⊗ k[P] -> A_0`.** Sending `b ⊗ p` to `(b,p)` for basis elements is an isomorphism
`B ⊗ k[P] ≅ k_0[T(K)]`. The linear extension of `κ` is an injective unital homomorphism `k_0[T(K)] -> A_0`. Let `ρ` be the
composite.

**5. An idempotent of `k[P]` that splits.** For dyadic `a` let `e_a` be the partial identity on `[a,∞) ∩ Q`. Those used below
lie in `P`: `u e_0 u^(-1) = e_0`, `u e_1 u^(-1) = e_(1/2)`, `v e_0 v^(-1) = e_(1/2)`, `v e_1 v^(-1) = e_1`, because
`w e_a w^(-1) = e_(w(a))` for an increasing affine bijection `w`. Also `e_a e_b = e_(max(a,b))`. In `k[P]` put

    q = e_0 - e_1,    q_0 = u q u^(-1) = e_0 - e_(1/2),    q_1 = v q v^(-1) = e_(1/2) - e_1.

Then `q² = q ≠ 0`, `q_0² = q_0`, `q_1² = q_1`, `q_0 q_1 = q_1 q_0 = 0`, `q_0 + q_1 = q`, and so `q q_j = q_j q = q_j`. Put
`s'_0 = uq`, `s'_1 = vq`, `t'_0 = q u^(-1)`, `t'_1 = q v^(-1)`. Then `s'_j = q_j s'_j`, `t'_j = t'_j q_j`, so these lie in
`q k[P] q`. Moreover `t'_j s'_j = q`, `t'_0 s'_1 = t'_0 q_0 q_1 s'_1 = 0`, `t'_1 s'_0 = 0`, and
`s'_0 t'_0 + s'_1 t'_1 = q_0 + q_1 = q`.

**6. The map `φ`.** Put `j(b) = ρ(b ⊗ q)`, `φ = i∘j`, and `s_l = iρ(1 ⊗ s'_l)`, `t_l = iρ(1 ⊗ t'_l)`. Since `q² = q ≠ 0`, `j` is
an injective homomorphism. So `φ` is injective, `φ(B) ⊆ A`, and `p = φ(1) ∈ A`, hence `p ≠ 1`. As
`(b ⊗ q)(1 ⊗ s'_l) = b ⊗ s'_l = (1 ⊗ s'_l)(b ⊗ q)`, and likewise for `t'_l`, the `s_l, t_l` commute with `φ(B)`. The other
relations in item 3 follow from 5. This proves items 2 and 3.

**7. The separating vector.** Let `W = ρ(B ⊗ k[P]) ⊆ A_0`, with basis `κ(τ)`, `τ ∈ T \ {0_T}`. By the separator property the
linear map `D : W ⊗ W^op -> A_0`, `x ⊗ y^op ↦ xzy`, sends distinct basis elements to distinct basis elements of `A_0`. So it
is injective. As `j(B) ⊆ W` and tensor products over `k` preserve injectivity, `i∘D∘(j ⊗ j^op) : R -> B` is injective. For
`r = Σ a_ν ⊗ b_ν^op` its value is `Σ i(j(a_ν)) i(z) i(j(b_ν)) = ψ(r)·i(z)`. So `b* = i(z)` satisfies item 4. ∎

**Credit.** The argument is that of the source cited in the claim, rewritten here with every step checked.

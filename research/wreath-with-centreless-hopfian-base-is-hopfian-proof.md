---
rg: 2
id: wreath-with-centreless-hopfian-base-is-hopfian-proof
kind: route
title: The images of the base factors commute and are permuted, which leaves no room for a kernel
target: wreath-with-centreless-hopfian-base-is-hopfian
requires: []
---
**Notation.** `W = Δ ≀ Γ = B ⋊ Γ`, `B = ⊕_{g∈Γ} Δ(g)`, where `Δ(g)` is the copy of `Δ` at coordinate `g`, and `u(g) ∈ Δ(g)` is the element with value `u ∈ Δ`. Elements are `(f, γ)` with `f : Γ -> Δ` of finite support, and `(f,γ)(f',γ') = (f · γf', γγ')`, `(γf)(x) = f(γ^{-1}x)`. So
`(f,γ) u(k) (f,γ)^{-1} = (f(γk) u f(γk)^{-1})(γk)`. Commutators are `[a,b] = aba^{-1}b^{-1}`, `Δ' = [Δ, Δ]`, and `Z(Δ)` is the centre.

Let `φ : W -> W` be a surjective endomorphism. Put `N_g = φ(Δ(g))` and `N = φ(B)`. Then
- `N` is normal in `W`; the `N_g` commute with each other, generate `N`, and are normal in `N`;
- `φ(γ) N_g φ(γ)^{-1} = N_{γg}` for `γ ∈ Γ`.

If `Δ ≀ Γ` is Hopfian then `Δ` is Hopfian: a surjective endomorphism of `Δ` with nontrivial kernel, applied to every coordinate, gives one of `W`. The rest is about the other direction. We may assume that `Δ` and `Γ` are nontrivial.

## Lemma 1. If `Γ` has at least three elements and `Δ' ⊄ Z(Δ)`, then `N <= B`.

Suppose not. Then some `N_g` is not contained in the normal subgroup `B`, and by conjugation none is. Choose `n_g = (f_g, γ_g) ∈ N_g` with `γ_g ≠ 1`, for each `g ∈ Γ`. Fix `k ∈ Γ`.

(a) For `u ∈ Δ` put `y_u = [u(k), n_g]` for one fixed `g`. Since `N` is normal in `W`, `y_u ∈ N`. It lies in `B`, its value at `k` is `u`, and otherwise it is supported at `γ_g k ≠ k`.

(b) For `v ∈ Δ`, `[v(k), y_u] = [v,u](k) ∈ N`. So `δ(k) ∈ N` for every `δ ∈ Δ'`.

(c) For `δ ∈ Δ'` and `g ∈ Γ` put `x_g(δ) = [δ(k), n_g]`. By (b) and since `N_g` is normal in `N`, `x_g(δ) ∈ N_g`. Its value at `k` is `δ`, its value at `γ_g k` is `c_g(δ)^{-1}`, where `c_g` is conjugation by `f_g(γ_g k)`, and it is trivial elsewhere.

Let `δ ∈ Δ'`, `δ ≠ 1`, and `g ≠ g'`. Then `n_g` commutes with `x_{g'}(δ) ∈ N_{g'}`, whose support is `{k, γ_{g'}k}`. Conjugation by `n_g` moves this support to `{γ_g k, γ_g γ_{g'} k}`. As `γ_g k ≠ k`, we get `γ_g k = γ_{g'} k` and `γ_g γ_{g'} k = k`. So all `γ_g` are equal to one element `τ`, and `τ^2 = 1`.
Compare values at `τk`: conjugation by `n_g` moves the value `δ` at `k` to `c_g(δ)` at `τk`, and `x_{g'}(δ)` has the value `c_{g'}(δ)^{-1}` there. So `c_g(δ) = c_{g'}(δ)^{-1}` whenever `g ≠ g'`.

Take three different elements `g, g', g''` of `Γ`. Then `c_g(δ) = c_{g'}(δ)^{-1} = c_{g''}(δ)` and `c_g(δ) = c_{g''}(δ)^{-1}`. So `δ^2 = 1`, all `c_g(δ)` are equal, and `x_g(δ) = x` does not depend on `g`. Since `x ∈ N_g` for every `g`, and different `N_g` commute, `x` commutes with every `N_g`, so with `N`, so with
`y_u` for every `u ∈ Δ`. At the coordinate `k` this says `[δ, u] = 1`. So every `δ ∈ Δ'` is central, a contradiction. ∎

## Lemma 2. If `N <= B` and `Γ` is Hopfian, then `φ(B) = B`, `ker φ <= B`, and `φ` induces an automorphism `α` of `Γ = W/B`.

`φ` induces a surjective endomorphism `α` of `W/B`, which is injective. So `φ(w) ∈ B` implies `w ∈ B`. Since `φ` is surjective, `φ(B) = B`. ∎ (This is Lemma 2.14 of Bradford and Fournier-Facio.)

## Lemma 3. Let a group `B` with trivial centre be a direct sum of subgroups `L_a` and also of subgroups `M_b`. Then `L_a = ⊕_b (L_a ∩ M_b)`.

Let `π_b : B -> M_b` be the projection. Let `l ∈ L_a`, `l' ∈ L_{a'}`, `a' ≠ a`. Then `π_b(l)` commutes with `π_c(l')` for `c ≠ b`, so `[π_b(l), l'] = [π_b(l), π_b(l')] = π_b([l,l']) = 1`. So `π_b(l)` commutes with all `L_{a'}`, `a' ≠ a`. The centralizer of `⊕_{a'≠a} L_{a'}` in `B` is
`L_a` times the centre of `⊕_{a'≠a} L_{a'}`, which is trivial. So `π_b(L_a) ⊆ L_a`, and every `l ∈ L_a` is the product of the `π_b(l) ∈ L_a ∩ M_b`. ∎

## Theorem 1 when `Γ` has at least three elements

`Δ` is centreless and nontrivial, so it is not abelian and `Δ' ⊄ Z(Δ) = 1`. By Lemmas 1 and 2, `φ(B) = B`, `ker φ <= B`, and `φ(γ) = (b_γ, α(γ))` with `α ∈ Aut(Γ)`.

The centre of `B` is trivial. The subgroups `N_g` are normal in `N = B`, commute with each other and generate `B`. An element of `N_g ∩ ⟨N_{g'} : g' ≠ g⟩` commutes with all `N_{g'}` and with `N_g`, so it is central and trivial. Hence `B = ⊕_g N_g`. By Lemma 3, applied in both directions,

    N_1 = ⊕_{h∈Γ} (N_1 ∩ Δ(h)),      Δ(1) = ⊕_{γ∈Γ} (N_γ ∩ Δ(1)).

Conjugation by `φ(γ)` maps `N_1` onto `N_γ`, and `Δ(h)` onto `Δ(α(γ)h)`. For `h ∈ Γ` let `γ = α^{-1}(h^{-1})`. Then conjugation by `φ(γ)` is an isomorphism `N_1 ∩ Δ(h) -> N_γ ∩ Δ(1)`. As `h` runs over `Γ`, so does `γ`. Hence `N_1 ≅ Δ(1) ≅ Δ`.

So `φ` restricts to a surjective homomorphism from `Δ(1) ≅ Δ` onto `N_1 ≅ Δ`. Since `Δ` is Hopfian, it is injective. By conjugation `φ` is injective on every `Δ(g)`. Since `φ` maps `B = ⊕ Δ(g)` to `⊕ N_g = B` summand by summand, it is injective on `B`. As `ker φ <= B`, `φ` is injective.

## Theorem 1 when `Γ = {1, τ}`

If `N <= B`, the argument above works. Suppose `N ⊄ B`. As in Lemma 1, `N_1 ⊄ B` and `N_τ ⊄ B`; choose `n_1`, `n_τ` as there, and fix `k`. Since `W = φ(B)φ(Γ) = N ∪ φ(τ)N`, the index of `N` in `W` is at most 2.

*`N ≠ W`.* Otherwise `N_1` and `N_τ` are normal in `W`, so `[u(k), n_1] ∈ N_1` and `[v(k), n_τ] ∈ N_τ` for all `u, v ∈ Δ`. They commute, and at `k` their values are `u` and `v`. So `Δ` is abelian, a contradiction.

*The structure of `Δ`.* So `N` has index 2 and `φ(τ) ∉ N`. Since `N` maps onto `Γ`, there is `w ∈ φ(τ)N` with `w ∈ B`. Elements of `N` normalize `N_1` and `N_τ`, and `φ(τ)` exchanges them, so `w` exchanges them. Let `P` and `Q` be the projections of `N_1 ∩ B` and `N_τ ∩ B` to coordinate `k`.
- `N ∩ B` normalizes `N_1 ∩ B` and `N_τ ∩ B`, and by (a) it projects onto `Δ` at `k`. So `P` and `Q` are normal in `Δ`. Since `w ∈ B` exchanges `N_1 ∩ B` and `N_τ ∩ B`, `P` and `Q` are conjugate in `Δ`. So `P = Q`. Since `N_1` and `N_τ` commute, `P` is abelian.
- `N_1 ∩ B` and `N_τ ∩ B` have index 2 in `N_1` and `N_τ`. So their product has index at most 4 in `N = N_1 N_τ`, and index at most 2 in `N ∩ B`, which has index 2 in `N`. Projecting to `k`, `P` has index at most 2 in `Δ`. Since `Δ` is not abelian, the index is 2.
- Let `s ∈ Δ \ P`. An element of `P` that commutes with `s` is central in `Δ`, so it is 1. This applies to `s^2`, to `p · sps^{-1}` for `p ∈ P`, and to elements of order 2 in `P` once we know `sps^{-1} = p^{-1}`. So `s^2 = 1`, `sps^{-1} = p^{-1}` for all `p ∈ P`, and `P` has no elements of order 2. Also `P ≠ 1`.

*The structure of `W`.* Write `P` additively and put `A = P(1) ⊕ P(τ) = P^2`. Then `W = A ⋊ D`, where `D = ⟨s(1), s(τ), τ⟩` is the dihedral group of order 8, acting on `P^2` by the signed permutation matrices. The action is faithful because `P ≠ 0` has no 2-torsion.

*An abelian normal subgroup `L` of `W` lies in `A`.* Let `l ∈ L` have image `d ≠ 1` in `D`. For `a ∈ A` the commutator `[a, l] = (1 − d)a` lies in `L ∩ A`, so it commutes with `l`, that is `(1 − d)^2 a = 0`. If `d^2 = 1`, then `(1 − d)^2 = 2(1 − d)`, so `(1 − d)a = 0` for all `a`, against faithfulness. If `d` has order 4, then `d^2 = −1` and
`(1 − d)^2 = −2d`, so `2A = 0`, a contradiction.

*End of the proof.* So `φ(A) <= A`, and `φ` induces a surjective, hence bijective, endomorphism `β` of the finite group `D = W/A`. As in Lemma 2, `φ(A) = A` and `ker φ <= A`. Let `M = φ|_A`. Then `M(da) = β(d)M(a)` for `d ∈ D`, since `A` is abelian. The square of every automorphism of the dihedral group of order 8 is inner, so there is
`d_0 ∈ D` with `β^2(d) = d_0 d d_0^{-1}`, and `R = d_0^{-1}M^2` commutes with `D`. Write `R` as a 2 × 2 matrix over `End(P)`. It commutes with `diag(−1, 1)`, so its off-diagonal entries are killed by 2 and vanish. It commutes with the exchange of coordinates, so `R = diag(e, e)` with `e ∈ End(P)`. `M` is surjective, so `e` is. Then
`p s^i ↦ e(p) s^i` is a surjective endomorphism of `Δ = P ⋊ ⟨s⟩`. Since `Δ` is Hopfian, `e` is injective. So `R`, `M` and `φ` are injective. ∎

## Theorem 2

`Δ` is not nilpotent, so `Δ' ⊄ Z(Δ)`. If `Γ` is trivial, the claim is that `Δ` is Hopfian; the argument below covers it, with Lemma 1 not needed because `W = B`. Otherwise `Γ` has at least three elements, and by Lemmas 1 and 2, `φ(B) = B`, `ker φ <= B`, `φ(γ) = (b_γ, α(γ))` with `α ∈ Aut(Γ)`. For a subgroup `Z` of `Δ` write `Z[Γ] = ⊕_g Z(g)`.
The upper central series of `B` is `Z_i[Γ]`. A surjective homomorphism `B -> B` maps the `i`-th term of the upper central series into itself. So `φ(Z_i[Γ]) <= Z_i[Γ]` for all `i`.

*Start.* `φ` induces a surjective endomorphism of `W/Z_c[Γ] = (Δ/Z_c) ≀ Γ`, which is injective by Theorem 1. So `φ^{-1}(Z_c[Γ]) = Z_c[Γ]`.

*Step from `i` to `i − 1`.* Suppose `φ^{-1}(Z_i[Γ]) = Z_i[Γ]`. Then `φ(Z_i[Γ]) = Z_i[Γ]`. Put `A = Z_i/Z_{i-1}`. `φ` induces a surjective endomorphism `a` of `A[Γ] = Z_i[Γ]/Z_{i-1}[Γ]`. `B` acts trivially on this quotient, so `a(γx) = α(γ)a(x)`, and `(x, γ) ↦ (a(x), α(γ))` is a surjective endomorphism of `A ≀ Γ`. By hypothesis it is injective, so `a` is
injective, and `φ^{-1}(Z_{i-1}[Γ]) = Z_{i-1}[Γ]`.

After `c` steps, `φ^{-1}(1) = 1`. ∎

## Checks

- The hypothesis on the centre is needed, if the preprints cited in `wreath-of-hopfian-groups-can-be-non-hopfian` are right: there `Δ = Z/p`.
- Order two is special in Lemma 1: for `Δ = S_3` and `Γ = Z/2` the group `W = (Z/3)^2 ⋊ D_8` (`D_8` of order 8) has automorphisms that do not preserve `B`. They are induced by the matrix with rows `(1,1)`, `(1,−1)`, which normalizes the group of signed permutation matrices over `F_3`.
- Nonabelian free groups of finite rank are Hopfian (Malcev) and have trivial centre.
- For a finite top group `Γ` and `Δ` free of finite rank, `Δ ≀ Γ` is finitely generated and residually finite, so it is Hopfian by Malcev's theorem. So the printed question needs only the part of the proof with at least three elements in `Γ`.

**Search, 2026-12-15.** Queries: "wreath product of Hopfian groups Hopfian question Kourovka notebook 21.22 2026"; "wreath products Hopfian free base group Bradford Fournier-Facio question later results"; "surjective endomorphisms of wreath products of groups, Hopf property, nonabelian lamps". Read for the word "Hopfian": arXiv:2211.01510v2 (all of Sections 1, 2.3 and 5),
arXiv:2602.19235 (abelian bases, permutational products), arXiv:2610.42050 (Thompson-like groups), arXiv:2401.13520, arXiv:2609.33756. We found no earlier answer to Question 1.15.

---
rg: 2
id: splitting-with-regular-models-has-no-model-gap-proof
kind: route
title: "Bend the model along the edge; a gap would make the bending a sum of two invariant functions on the edges of the tree, which can't be square summable"
target: splitting-with-regular-models-has-no-model-gap
requires: []
---

**0. One constant for all models.** Suppose that `K` has a model gap. The gap condition doesn't depend on the finite generating set, so take `S` inside `A ∪ B`. Then there is `c > 0` such that for all models the spectrum in question lies in `{0} ∪ [c, ∞)`. Otherwise there are models `ψ^(i)` and spectral values `λ_i > 0` with `λ_i → 0`. The sum of `ψ^(1)_k, ..., ψ^(m(k))_k`, with `m(k) → ∞` slowly enough, is a model, and its spectrum contains all `λ_i`, so it has the accumulation point 0.

**1. Bending.** Let `Θ` be the model of `K^`, `φ_k` its restriction to `K`, `s_k = Θ_k(s)`, `x_k = (s_k + s_k*)/2`, so `||x_k|| ≤ 1`. For `0 < t ≤ 1` let `u_k = exp(i t x_k)`. As `s` commutes with `C`, `||[u_k, φ_k(h)]|| → 0` for each `h` in `C`. So `a → φ_k(a)` on `A` and `b → u_k φ_k(b) u_k*` on `B` define homomorphisms into the unitary group of the product of the matrix algebras modulo null sequences, which agree on `C`. Together they give a homomorphism of `K`. Lift it to a model `ψ^t` of `K`.

The sum `φ ⊕ ψ^t` is a model, and so is conjugation by it on matrices, with the normalized Hilbert-Schmidt norm. One of its blocks is `y → ψ^t_k(g) y φ_k(g)*` on `M_(n_k)`. Fix a free ultrafilter, let `H` be the Hilbert space ultraproduct of the spaces `M_(n_k)` with the norms `|y|² = tr(y*y)`, and `σ_t` the unitary representation of `K` on `H` that these maps give. By step 0 the spectrum of `Σ_(g in S) (1-σ_t(g))*(1-σ_t(g))` lies in `{0} ∪ [c, ∞)`.

**2. A fixed vector near 1.** The vector `1` in `H` is fixed by `σ_t(a)` for `a` in `A`. For `b` in `S ∩ B` we have `|σ_t(b)1 - 1| ≤ lim ||[u_k, φ_k(b)]|| ≤ 2t`. So the projection `w_t` of `1` to the fixed vectors of `σ_t` satisfies `|w_t - 1| ≤ c_1 t` with `c_1 = 2(|S|/c)^(1/2)`.

Let `M` be the tracial ultraproduct of the algebras `M_(n_k)`. Its space `L²(M)` is a closed subspace of `H`, and the projection onto it commutes with multiplication by bounded sequences from the left and from the right. So we may replace `w_t` by its projection to `L²(M)`. Write `φ` for the homomorphism `K → U(M)` and `x`, `u = exp(itx)` for the elements of `M` that come from `x_k`, `u_k`. The vector `w_t` is fixed, so

- `w_t` commutes with `φ(A)`;
- `u φ(b) u* w_t φ(b)* = w_t` for `b` in `B`, so `u* w_t` commutes with `φ(B)`.

**3. The derivative.** Put `α_t = (w_t - 1)/t` and `β_t = (u* w_t - 1)/t`. Then `|α_t| ≤ c_1`, `α_t` commutes with `φ(A)`, `β_t` with `φ(B)`, and

    β_t - α_t = ((u* - 1)/t) w_t.

For `t → 0` we have `(u* - 1)/t → -ix` in operator norm and `w_t → 1` in `L²(M)`. So the right side tends to `-ix` in `L²(M)`. Take a weak limit `α` of the `α_t` along some sequence `t → 0`; then `β_t` tends weakly to `β = α - ix`. So

    -ix = β - α,   α commutes with φ(A),   β commutes with φ(B).

**4. Down to the tree.** As the traces of `Θ_k(g)` tend to 0 for `g ≠ 1`, the elements that come from `Θ_k(g)`, `g` in `K^`, are orthonormal in `L²(M)`, and span a copy of `ℓ²(K^)`. The projection onto it commutes with conjugation by `K`. So we may project `α` and `β`. They become functions in `ℓ²(K^)` that are invariant under conjugation by `A`, or by `B`. Restrict them to the orbit `{ksk^-1 : k in K}`. By the normal form in the amalgam `K^` an element of `K` commutes with `s` only if it lies in `C`, and `s^-1` is not in this orbit. So the orbit is `K/C`, the set of edges of the tree of `A *_C B`. As `x = (s + s^-1)/2`, we get functions `f_A, f_B` in `ℓ²(K/C)`, the first invariant under `A`, the second under `B`, with

    f_A + f_B = δ_(e_0),   e_0 = C

(take `f_B = 2iβ`, `f_A = -2iα` on the orbit).

**5. Contradiction.** Choose `a` in `A` and `b` in `B`, both outside `C`. Let `e_1 = a e_0`, `e_2 = b a e_0`, `e_3 = a b a e_0`, and so on. By the normal form in `A *_C B` all the `e_j`, `j ≥ 0`, are different. Now `f_A(e_1) = f_A(e_0)`. Outside `e_0` we have `f_B = -f_A`. So `|f_A(e_1)| = |f_B(e_1)| = |f_B(e_2)| = |f_A(e_2)| = |f_A(e_3)| = ...`, and all these numbers are `|f_A(e_0)|`. As `f_A` is square summable, `f_A(e_0) = 0`. In the same way, starting with `b`, `f_B(e_0) = 0`. But the sum is 1. This contradiction proves the theorem.

**6. The corollary.** Let `g ≠ 1` in `K^`. If `g` lies in `K`, there is a finite quotient `F` of `K` in which `g` is not 1. Otherwise write `g` in normal form; it has finitely many letters from `K` outside `C`, and as `C` is closed in the profinite topology, there is a finite quotient `F` of `K` in which none of them lies in the image `D` of `C`. In both cases the image of `g` in `F *_D (D × ⟨s⟩)` is not 1. This is an amalgam of the finite group `F` with a group that has an infinite cyclic subgroup of finite index, over a finite group. So it is virtually free, hence residually finite. So `K^` is residually finite. For a decreasing sequence of normal subgroups of finite index with intersection 1 the regular representations of the quotients form a model with trace tending to 0 on every `g ≠ 1`. Apply the theorem. QED

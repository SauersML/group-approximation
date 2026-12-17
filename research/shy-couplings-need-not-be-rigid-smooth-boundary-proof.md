---
rg: 2
id: shy-couplings-need-not-be-rigid-smooth-boundary-proof
kind: route
title: "Use a hidden symmetry: the radial part of the motion has a symmetry that no rigid motion of the domain induces, because two cones with equal volume laws are not congruent"
target: shy-couplings-need-not-be-rigid-smooth-boundary
requires: []
---

Points of `R^7` are written `x = (z,t)` with `z` in `C^3 = R^6` and `t` in `R`. For `z, w` in `C^3` let `z·w = z_1w_1 + z_2w_2 + z_3w_3` (no complex conjugation) and `|z|^2 = |z_1|^2 + |z_2|^2 + |z_3|^2`.

## 1. A quartic with a hidden symmetry

Let `q(z) = 2|z·z|^2 - |z|^4`. Clearly `-|z|^4 ≤ q(z) ≤ |z|^4`.

**Lemma 1.** On `R^6`: `Δq = 0`, `|∇q|^2 = 16|z|^6`, and `z·∇q = 4q` (real inner product).

*Proof.* The last identity is Euler's, since `q` is homogeneous of degree 4. For real functions `f` on `C^3` we have `Δf = 4 Σ_j ∂_j ∂̄_j f` and `|∇f|^2 = 4 Σ_j |∂_j f|^2`, with `∂_j = ∂/∂z_j`. Put `P = z·z`. Then `Σ_j ∂_j ∂̄_j |P|^2 = Σ_j |2z_j|^2 = 4|z|^2`, so `Δ|P|^2 = 16|z|^2`. In `R^6` we have `Δ|z|^4 = 4·(4 + 6 - 2)|z|^2 = 32|z|^2`. So `Δq = 0`. Next, `∂_j q = 4z_j P̄ - 2|z|^2 z̄_j`, and

`Σ_j |∂_j q|^2 = 16|z|^2|P|^2 + 4|z|^6 - 16|z|^2|P|^2 = 4|z|^6`. QED

**Lemma 2.** Under the uniform law on the unit sphere `S^5` the random variable `q` has the same law as `-q`.

*Proof.* On `S^5` Lemma 1 gives `Δ_S q = -4·8 q = -32q` and `|∇_S q|^2 = 16 - 16q^2`. The integral of `Δ_S(q^k)` is zero, so the moments `M_k = ∫ q^k` satisfy `(32 + 16(k-1)) M_k = 16(k-1) M_(k-2)`. For `k = 1` this is `M_1 = 0`. Hence all odd moments vanish. As `q` is bounded, its law is symmetric. QED

**Lemma 3.** There is no linear isometry `O` of `R^6` with `q ∘ O = -q`.

*Proof.* On the real subspace `R^3` of `C^3` we have `q(z) = |z|^4`. So `q(w) = -|w|^4`, that is `w·w = 0`, for all `w` in the 3-dimensional real subspace `V = O(R^3)`. By polarization `w·w' = 0` for all `w, w'` in `V`, and then also for all `w, w'` in the complex span of `V`. This span has complex dimension at least 2, but a subspace of `C^3` on which the nondegenerate form `z·w` vanishes has dimension at most 1. Contradiction. QED

**The group and its invariants.** Let `G = U(1) × SO(3)` act on `C^3` by `z -> e^(ia) S z`, and trivially on `t`. It is connected and preserves `|z|`, `q` and `t`. Put `Ψ(x) = (u, q, t) = (|z|^2, q(z), t)`.

(1.1) *Two points are in the same orbit of `G` if and only if `Ψ` takes the same value.* Write `z = a + ib` as the real `2 × 3` matrix with rows `a, b`. Its singular values `s_1 ≥ s_2 ≥ 0` satisfy `|z|^2 = s_1^2 + s_2^2` and `q = |z|^4 - 8 s_1^2 s_2^2`, so they are determined by `Ψ`. Two matrices with the same singular values differ by `O(2) × O(3)`, and the determinants can be made 1 by the signs of the rows and of the third column.

(1.2) *Polynomials invariant under `G` are polynomials in `|z|^2, q, t`.* The invariants of `SO(3)` for two vectors are the polynomials in `|a|^2, |b|^2, a·b`, that is, in `|z|^2` and the real and imaginary part of `z·z`. `U(1)` multiplies `z·z` by `e^(2ia)`, so `|z|^2` and `|z·z|^2` are left. By a theorem of G. Schwarz (Topology 14 (1975), 63-68) smooth invariant functions are smooth functions of `|z|^2, q, t`.

**The hidden symmetry** is `s(u,q,t) = (u,-q,-t)`, acting on the values of `Ψ`. By Lemma 3 it does not come from an isometry of `R^7`. But for smooth `h` and `f = h ∘ Ψ`, Lemma 1 gives `|∇f|^2 = Γ(h) ∘ Ψ` with

(1.3) `Γ(h) = 4u h_u^2 + 16 q h_u h_q + 16 u^3 h_q^2 + h_t^2`, and so `Γ(h ∘ s) = Γ(h) ∘ s`.

And by Lemma 2 and scaling, the image under `Ψ` of Lebesgue measure on `R^7` is invariant under `s`.

## 2. The domain

**Lemma 4.** There is a bounded connected open set `D` in `R^7` with smooth boundary such that

1. `D` is the full preimage of a set `B = Ψ(D)`, and `s(B) = B`;
2. the closure of `D` does not meet `K = {(z,t) : q(z) = 0, t = 0}`;
3. `D` contains a point `(0,t_0)` with `t_0 > 0`;
4. `∫_D t q(z) dx ≠ 0`, and `∫_D t^2 dx ≠ (1/6) ∫_D |z|^2 dx`.

*Proof.* Let `F(x) = (q(z)^2 + t^2)/(1 + |x|^2)^5`. It is smooth, a function of `Ψ` that is invariant under `s`, it vanishes exactly on `K`, and it tends to 0 at infinity. The complement of `K` contains the path that goes in straight lines from `e = (0,1)` to `(z_1,1)`, `(z_1,-1)` and `(0,-1)`, where `q(z_1) ≠ 0`. By Sard's theorem there is a regular value `η > 0` of `F` that is smaller than the minimum of `F` on this path. Let `D_0` be the connected component of `{F > η}` that contains `e`. It is bounded, its boundary lies in `{F = η}` and is smooth, and 2 and 3 hold.

`G` is connected and fixes `e`, so `D_0` is invariant under `G`, and by (1.1) it is the full preimage of `B_0 = Ψ(D_0)`. As the orbits are connected and `Ψ` is a quotient map onto its image (it is proper), the components of `{F > η}` are the preimages of the components of its image, and `s` permutes the latter. It maps `Ψ(0,1)` to `Ψ(0,-1)`, and both are in `B_0`. So `s(B_0) = B_0`.

*Property 4.* If `∫_(D_0) t q dx = 0`, change `D_0` a little. The function `tq` does not vanish on all of the boundary: on `{t = 0}` and on `{q = 0}` the set `{F = η}` has no interior points relative to these sets. Take `x_0` in the boundary with `t q ≠ 0`, and a smooth function `χ ≥ 0` of `(u,q,t)` with `χ = χ ∘ s` that is positive at `Ψ(x_0)` and vanishes outside small neighbourhoods of `Ψ(x_0)` and `s(Ψ(x_0))`. As `tq` is invariant under `s`, it has one sign there. For small `δ > 0` the component of `{F + δχ∘Ψ > η}` that contains `e` has all properties above, and it is `D_0` together with a set of positive measure on which `tq` has this one sign. So the integral is not 0. Finally replace `D` by `{(z,λt) : (z,t) in D}` with `λ > 0`. This keeps 1 to 3 and the first part of 4, and it multiplies the quotient of the two integrals in the second part by `λ^2`. QED

## 3. All symmetries of `D` have a common fixed point

**Lemma 5.** Each isometry `h` of `R^7` with `h(D) = D` fixes all points `(0,t)`. So it has a fixed point in `D`.

*Proof.* *The centroid of `D` is 0.* `D` is invariant under `(z,t) -> (-z,t)`, which is in `G`. And `∫_D t dx = 0`, since the image `m` of Lebesgue measure on `D` under `Ψ` is invariant under `s`. So `h` is linear.

*`h` preserves the `t`-axis.* `h` commutes with the matrix `∫_D x x^T dx`. The matrix is invariant under `G`, which acts irreducibly on `R^6`, so it is `a` times the identity on `R^6` and `b` on the `t`-axis, without mixed terms. By property 4 `a ≠ b`. So `h(0,1) = (0,1)` or `h(0,1) = (0,-1)`, and `h` maps `R^6` to itself by some linear isometry `O`.

*The second case is impossible.* Let `h(z,t) = (Oz,-t)`. For `w` in `R^6` put `M(w) = ∫_D t ⟨w,z⟩^4 dx`, with the real inner product. Since `h(D) = D`, `M(Ow) = -M(w)`. `M` is a quartic form invariant under `G`, so by (1.2) `M = a_1|w|^4 + b_1 q(w)`. The mean of `M` over the sphere is a constant times `∫_D t|z|^4 dx`, which is 0 by the invariance of `m` under `s`; the mean of `q` is 0; so `a_1 = 0`. By the Funk-Hecke formula `∫_(S^5) ⟨w,z⟩^4 q(w) dw = c q(z)` with `c > 0`, since `q` is a harmonic polynomial of degree 4. So `b_1 ∫_(S^5) q^2 = c ∫_D t q(z) dx ≠ 0`. Hence `q ∘ O = -q`, which contradicts Lemma 3. QED

## 4. The coupling

Let `P_s` be the semigroup of reflected Brownian motion on `D`, and `P_x` its law from `x` in the closure `cl D`.

**Lemma 6.** For continuous functions `h` on `Ψ(cl D)` let `S(h ∘ Ψ) = h ∘ s ∘ Ψ`. Then `P_s S f = S P_s f` for all continuous `G`-invariant functions `f` on `cl D` and all `s > 0`.

*Proof.* `D` is invariant under `G`, so `P_s` maps `G`-invariant functions to `G`-invariant ones. Let `H` be the closed subspace of `G`-invariant functions in `L^2(D)`. The reflected motion has the Dirichlet form `(1/2)∫_D |∇f|^2` on `H^1(D)`, and `P_s` on `H` belongs to its restriction to `H ∩ H^1(D)`. By averaging over `G`, the `G`-invariant functions that are smooth on `R^7` are dense there. By (1.2) they are `f = h ∘ Ψ` with smooth `h`, and `S` maps them to functions of the same kind. By (1.3) and the invariance of `m` under `s`, `S` preserves the `L^2` norm and the Dirichlet form. So `S` extends to a unitary map of `H` that preserves the form, and it commutes with `P_s`. For continuous `f` both sides are continuous, so the identity holds everywhere. QED

**Theorem.** Let `x, y` be in `cl D` with `Ψ(y) = s(Ψ(x))`. There is a co-adapted coupling `(X,Y)` of reflected Brownian motions in `D` from `x` and `y` with `Ψ(Y_t) = s(Ψ(X_t))` for all `t`. And there is `ε > 0`, depending only on `D`, with `|X_t - Y_t| ≥ ε` for all `t ≥ 0`.

*Proof.* *The radial part.* By (1.1) and since `P_s` preserves `G`-invariant functions, `Ψ(X_t)` is a Markov process for the filtration of `X`: for continuous `h` there is a continuous `h_s` with `P_s(h ∘ Ψ) = h_s ∘ Ψ`, so `E[h(Ψ(X_(t+s))) | X_r, r ≤ t] = h_s(Ψ(X_t))`. By Lemma 6 the process `s(Ψ(X))` under `P_x` has the same law as `Ψ(Y)` under `P_y`.

*Construction.* Let `X` have law `P_x`, and put `N = Ψ(X)`. Given `X`, choose `Y` from the conditional law of a path with law `P_y`, given that its radial part is `s(N)`. Then `Y` has law `P_y`, `Ψ(Y) = s(N)`, and `X` and `Y` are independent given the whole path `N`.

*It is co-adapted.* Let `F_t` be generated by `X_r` and `Y_r` with `r ≤ t`. By the Markov property of the radial part, the future of `Ψ(Y)` after `t` and the path `(Y_r)_(r ≤ t)` are independent given `(Ψ(Y_r))_(r ≤ t)`. So for bounded `k = k(Y_r, r ≤ t)` the conditional mean `E[k | N]` is a function `k'` of `(N_r)_(r ≤ t)` only. This is a function of `(X_r)_(r ≤ t)`. Let `g` be a bounded function of `(X_r)_(r ≤ t)` and `v` a bounded function of `(X_r)_(r ≥ t)`. By the independence given `N`, and then by the Markov property of `X`,

`E[v g k] = E[v g k'] = E[E_(X_t)[v] g k'] = E[E_(X_t)[v] g k]`.

The last step is the first one with `E_(X_t)[v]` in place of `v`. So given `F_t` the future of `X` has the law `P_(X_t)`. The same argument works for `Y`. Hence both are reflected Brownian motions for `(F_t)`; since `D` is smooth, the driving Brownian motions are Brownian motions for `(F_t)` too.

*Distance.* The set of all `(x,y)` in `cl D × cl D` with `Ψ(y) = s(Ψ(x))` is compact. If `x = y` for one of its points, then `q = -q` and `t = -t`, so `x` is in `K`. This is excluded by property 2. So `|x - y|` has a positive minimum `ε` on this set. QED

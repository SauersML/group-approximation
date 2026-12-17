---
rg: 2
id: matrix-price-in-mf-groups-is-at-least-l1-filling-proof
kind: route
title: "A model of an MF group contains nearly orthonormal vectors that move like a large ball of the group, and phases on finitely many edges of the Cayley graph can be glued onto them"
target: matrix-price-in-mf-groups-is-at-least-l1-filling
requires: []
---

Notation as in the claim. "Relator error" of a tuple `u` of unitary matrices means `max_r ||r(u) - 1||`. If two words `v, v'` are equal in `G`, then `||v(u) - v'(u)||` is at most a constant times the relator error, and the constant depends only on `v` and `v'`.

## Step 1. A ball of the group inside a model
**Lemma.** Let `B` be a finite subset of `G` and `τ > 0`. There are an `n`, unitary `n x n` matrices `u_s` with relator error at most `τ`, and orthonormal vectors `e_h`, `h` in `B`, with `||u_s e_h - e_(sh)|| ≤ τ` whenever `h` and `sh` are in `B`.

*Proof.* Let `X` be the set of all `g^-1 h` with `g ≠ h` in `B`. Choose a word `v_x` for each `x` in `X`. As `G` is MF, there is `c > 0` such that for every `ε > 0` some tuple `u` of unitary matrices has relator error at most `ε` and `||v_x(u) - 1|| ≥ c` for all `x` in `X`. One tuple must do this for all `x` at once. If MF is defined by finite sets and `ε`, this is part of the definition. If one starts from an embedding into the unitary group of `prod M_(n_k) / sum M_(n_k)`, each `x` may be far from 1 only along its own subsequence; then choose for each `x` a tuple far out in its subsequence and take the direct sum of these finitely many tuples. The relator error of the sum is the largest of the errors, and `||v_x - 1||` is the largest of the distances.

The matrix `v_x(u)` is normal, so it has a unit eigenvector `ζ` with an eigenvalue `μ`, `|μ - 1| ≥ c`. In the tuple `u ⊕ 1` the unit vector `ξ_x = (ζ ⊕ 1)/√2` satisfies `<v_x(u ⊕ 1) ξ_x, ξ_x> = (μ + 1)/2`. This number has absolute value `sqrt(1 - |μ - 1|^2/4) ≤ q`, where `q = sqrt(1 - c^2/4) < 1`.

Let `ρ` be the tensor product, over all `x` in `X`, of `D` copies of `u ⊕ 1` each, and `ξ` the product of the vectors `ξ_x`, each taken `D` times. Then `|<v_x(ρ) ξ, ξ>| ≤ q^D` for every `x` in `X`, since the other factors have absolute value at most 1. The relator error of `ρ` is at most `|X| D ε`.

Choose a word `w_h` for each `h` in `B` and put `δ_h = w_h(ρ) ξ`. For `g ≠ h` the number `<δ_h, δ_g> = <(w_g^-1 w_h)(ρ) ξ, ξ>` differs from `<v_x(ρ) ξ, ξ>`, `x = g^-1 h`, by at most a constant times the relator error. The words `s w_h` and `w_(sh)` are equal in `G`, so `||ρ_s δ_h - δ_(sh)||` is also at most a constant times the relator error. First choose `D` so large that `q^D` is as small as we like, then `ε` so small that all these errors are. The Gram matrix of the `δ_h` is then as close to 1 as we like, and `e_h = Σ_g (Gram^(-1/2))_(g,h) δ_g` is an orthonormal family as close to the `δ_h` as we like. []

## Step 2. Phases on finitely many edges
Let `φ` be a real function on the edges `(h, s)`, zero outside a finite set. For a word `v` and `h` in `G` let `φ_v(h)` be the sum of `φ` along the path of `v` from `h`; an edge that is passed backwards counts with a minus sign.

**Lemma.** For every `η > 0` there are unitary matrices `U_s` with

    ||r(U) - 1|| ≤ max_h |φ_r(h)| + η  for all r in R,     ||w(U) - 1|| ≥ |e^(i φ_w(1)) - 1| - η.

*Proof.* Let `B_0` be a finite set that contains 1 and both ends of every edge with `φ ≠ 0`. Let `m` be the greatest length of `w` and of the words in `R`. Let `B` be the set of all `v h` with `h` in `B_0` and `v` a word of length at most `2m`. Take `u` and `e_h` from Step 1 for this `B` and a small `τ`. Let `p_h` be the projection onto `e_h`, and put

    D_s = 1 + Σ_(h in B_0) (e^(i φ(h,s)) - 1) p_h,       U_s = u_s D_s.

Both are unitary. For a word `v` of length at most `m` write `v(U)` as a product of the factors `(u_s D_s)^(±1)` and move all `u` to the right. Each `D_s^(±1)` is then conjugated by `u_y` for some word `y` of length at most `m`, a beginning of `v`. As `y h` is in `B` for `h` in `B_0`, the matrix `y(u) p_h y(u)^*` is close to `p_(yh)`. So `v(U)` is as close as we like to `E_v v(u)`, where `E_v` is a product of matrices of the form `1 + Σ (phase - 1) p_g` with `g` in `B`. These commute. They are diagonal in the `e_g` and equal to 1 on the orthogonal complement of all `e_g`.

*The entry of `E_v` at `e_g`, for `v = 1` in `G`.* It is the product of all phases that the path of `v` ending at `g`, read from right to left, collects. As `v = 1` in `G`, this is the path from `g` to `g`, and the entry is `e^(i φ_v(g))`. For an inverse letter: `U_s^-1 = D_s^* u_s^*` first moves `e_h` close to `e_(s^-1 h)` and then multiplies it by `e^(-i φ(s^-1 h, s))`, as it should.

For `v = r` the matrix `r(u)` is close to 1, so `||r(U) - 1||` is at most `max_g |e^(i φ_r(g)) - 1|` plus a small error, and `|e^(it) - 1| ≤ |t|`. For `v = w` the matrix `w(u)` is close to 1, because `w` is a product of finitely many conjugates of relators and their inverses, and this number is fixed before `τ`; and `w(U) e_1` is close to `e^(i φ_w(1)) e_1`. All errors go to 0 with `τ`. []

## Step 3. Duality
Let `V` be the space of all functions `δφ(h,r) = φ_r(h)` on `G x R` with `φ` as in Step 2. These functions have finite support, so `V` lies in `c_0(G x R)`. As `w = 1` in `G`, the cycle `c_w` is a finite sum of loops of relators: the path of `g r g^-1` contributes exactly the loop of `r` at `g^-1`, because the way there and the way back cancel. So `φ_w(1) = φ(c_w)` depends only on `δφ`, and `δφ -> φ(c_w)` is a linear functional `F` on `V`, bounded by the number of these loops. By Hahn-Banach its norm is the smallest norm of an extension to `c_0(G x R)`, that is, of an `a` in `l^1(G x R)` with `Σ a(h,r) φ_r(h) = φ(c_w)` for all `φ` with finite support. This says that `Σ a(h,r) (loop r at h) = c_w`; the sum converges in `l^1` because each loop has norm at most `M`. So

    ||F|| = A_1(w),  and the minimum is attained.

The same equation gives `||c_w||_1 ≤ M A_1(w)`.

## Step 4. The theorem
Let `A = A_1(w) > 0` and `0 < κ < 1`. By Step 3 there is `φ` with finite support, `|φ_r(h)| ≤ 1` for all `h` and `r`, and `φ(c_w) ≥ (1 - κ) A`. Multiply `φ` by `π/φ(c_w)`. Now `φ_w(1) = π`, and all `|φ_r(h)|` are at most `π/((1 - κ) A)`. Step 2 gives matrices with relator errors at most `π/((1 - κ)A) + η` and `||w(U) - 1|| ≥ 2 - η`. With `η/2` in place of `η`, and `κ` so small that `π/((1 - κ)A) + η/2 ≤ π/A + η`, this is the theorem. The bound for `C` follows with `η -> 0`: `2 ≤ C π / A`.

**The corollary.** Suppose `G` is MF. Choose `k` with `π/A_1(w_k) < e/2`, and `η < min(e/2, δ)`. The matrices of the theorem have relator errors below `e` and `||w_k(U) - 1|| ≥ 2 - η > 2 - δ`, a contradiction. If the numbers `||c_(w_k)||_1` are unbounded, so are the `A_1(w_k)`. QED

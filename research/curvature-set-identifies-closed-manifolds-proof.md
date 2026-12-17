---
rg: 2
id: curvature-set-identifies-closed-manifolds-proof
kind: route
title: Proof that the exact set of curvature tensors of a generic metric identifies a closed manifold of dimension at least five up to finite covers
target: curvature-set-identifies-closed-manifolds
requires: []
---
Written by an AI agent on 16 December 2026.

Closed manifolds are smooth and connected, of dimension `n`. `Curv` = algebraic curvature tensors on `R^n`, `D = dim Curv = n^2(n^2-1)/12`, `d = n(n-1)/2`. `A(g)` in `Curv` = all curvature tensors of `g`, at all points, in all orthonormal frames. `P(M)` = orthonormal frame bundle. The element `-1` of `O(n)` acts trivially on `Curv`.

**Theorem.** *Let `n >= 5` and let `M` be closed. For a generic metric `g` on `M` (a dense G_delta set) the following holds: if `(N,h)` is a closed Riemannian `n`-manifold with `A(h) = A(g)`, there is a locally isometric finite covering `N -> M`.*

**Corollary.** *Two generic metrics, on any two closed `n`-manifolds, with the same set of curvature tensors are isometric.* (Coverings both ways, so the volumes agree and the degree is 1.)

The theorem says nothing about sets that are only close to each other, and nothing about `A(h)` a proper subset of `A(g)`, unless it contains a tensor from outside the thin set `Z` below.

## 1. The linear system

Let `R` in `Curv`, and `T : R^n -> Curv` linear with the second Bianchi identity (as `T = ∇R`). For `B` in `End(R^n)` and `A : R^n -> so(n)` put

    L(B,A)(X,Y,Z) = cyclic sum over X,Y,Z of  [ T_(BX)(Y,Z) - (A_X · R)(Y,Z) ].

Always `L(id,0) = 0`. Call `(R,T)` **good** if `ker L` is spanned by `(id,0)`.

**Lemma K.** *For every `n >= 5` there is a good `(R,T)`.* (Proof in Section 3. For `n = 5` these are 75 equations for 75 unknowns.)

Good pairs form the complement of a proper algebraic subset, invariant under `O(n)`. The 3-jet of a metric at a point can be chosen so that `(R, ∇R)` there is any given pair, because the tensors `T` with the second Bianchi identity form an irreducible representation of `GL(n)`. So for a countable dense set of points `y_i` a generic `g` is good at every `y_i`, and

    Z = { y in M : (R, ∇R)(y) is not good }   is closed with empty interior.

## 2. Proof of the theorem

Let `g` be generic in this sense and in that of Lemma 2 in Section 4: all stabilizers are `{1,-1}` and `P(M)/±1 -> Curv` is an embedding. Let `A(h) = A(g)`.

**The map.** `P(N) -> A(g) = P(M)/±1` is smooth and equivariant. It gives a smooth map `f : N -> M`, onto because `A(h) = A(g)`. Over small open sets of `N` it lifts to an `O(n)`-equivariant `Φ : P(N) -> P(M)` with `R_g ∘ Φ = R_h`.

**Bianchi.** Let `θ, ω` be the soldering and connection forms. Then `Φ*θ_M = Bθ_N` and `Φ*ω_M = ω_N + Aθ_N`; `B` is `df` in frames. From `dR + ω·R = (∇R)(θ)` on both sides, `∇_X R_h = T_(BX) - A_X·R` with `(R,T) = (R_g, ∇R_g) ∘ Φ`. The second Bianchi identity of `h` says `L(B,A) = 0`.

**Outside Z.** If `f(x)` is not in `Z`, then `B = λ id` and `A = 0` near `x`. So `Φ*ω_M = ω_N`, the curvature forms agree, `R(λθ, λθ) = R(θ,θ)`, and `λ^2 = 1` since `R ≠ 0` (the stabilizer of 0 is `O(n)`). So `f` is a local isometry on the open set `V = f^(-1)(M - Z)`. It is not empty, as `f` is onto.

**Everywhere.** Let `C` be the closure of `V`; there `df` is orthogonal, by continuity. If `C ≠ N` there is `x` in `C` that is a limit of points outside `C`. `df_x` is invertible, so `f` is a diffeomorphism from a neighbourhood `W` of `x` onto an open set. Then `W - C` is open, not empty, and `f(W - C)` is an open set inside `Z`: impossible. So `C = N`, `f` is a local isometry of closed manifolds, hence a finite covering. []

## 3. Proof of Lemma K

`e_1, ..., e_n` orthonormal; `A_(e_l) e_j = Σ_i a^l_ij e_i`; `B e_l = Σ_m B_ml e_m`. `L(B,A)` has components `W_(ljk;pq)`: the coefficient of `e_p ∧ e_q` in `L(B,A)(e_l,e_j,e_k)`.

**R diagonal:** `R(e_i ∧ e_j) = k_ij e_i ∧ e_j`, with generic `k_ij = k_ji`.
**T_0:** `(T_0)_X(Y,Z) = Σ_m X_m e_m ∧ (Y_m H_m Z - Z_m H_m Y)` with symmetric `H_m = (h^m_ij)` on the complement of `e_m`. The Bianchi identity holds as `X_m Y_m` is symmetric. Write `τ_mj = h^m_jj`.

A direct computation gives, for different indices, the following. The signs of the `x` (three different indices) and of the `v` (one index twice) are chosen separately; these are different entries of `A`.

- **(I)** `i` not in `{l,j,k}`, component `(ljk; ik)`. Put `x_l = a^l_ij`, `x_j = a^j_li`, `x_i = a^i_jl` and `d_l = k_jk - k_ik`, `d_j = k_ik - k_lk`, `d_i = k_lk - k_jk` (sum 0). The three equations with the same `k` and the same triple `{i,j,l}` together say: for some number `c^k`

      x_l d^k_l = h^k_ij B_kl + c^k,   and the same for x_i, x_j.

- **(II)** component `(ljk; jk)`. With `b_j = B_jl`, `v_j = -a^j_jl`, `p_jk = k_lk - k_jk` (all for fixed `l`), and if the `H_m` are diagonal:

      b_j τ_jk + b_k τ_kj = v_j p_jk + v_k p_kj     for all pairs j,k different from l.

- **(III)** all five indices different: 0.

Diagonal entries of `B` never occur, so `ker L` contains all `(diag, 0)`.

**Graph remark.** If in (II) the left side vanishes on the edges of a connected graph on the indices `≠ l` that contains a cycle, then `v = 0` for generic `k`: going around the cycle multiplies `v_j` by a factor that is not 1 for generic `k`.

**Perturbation remark.** Let `K` be a subspace of `ker M_0 ∩ ker M_1`. If `u` in `ker M_0` and `M_1 u` in `im M_0` imply that `u` is in `K`, then `ker(M_0 + εM_1) = K` for small `ε ≠ 0`. (Divide by `K`. Take unit vectors `u_ε` in the kernels and a limit `u`: `M_0 u = 0`, and `M_1 u_ε` is in the closed set `im M_0`.)

**Step 1, n >= 6: for generic diagonal `H_m` the kernel is `(diag, 0)`.** In (I) `h = 0`: `x_l d^k_l = c^k` for at least two `k`; as the vectors `d^k` are not proportional and have no zero entry, `x = 0`. In (II), for each `l`, it is enough to find one `τ` for which only `b = v = 0` solves it. Let `τ_jk = 1` along an oriented Hamiltonian cycle on the `n-1 >= 5` indices, and 0 otherwise. The other edges form a connected graph with a cycle, so `v = 0`, and then `b_j τ_jk = 0` along the cycle, so `b = 0`.

**Step 1, n = 5: for a suitable `T_0` the kernel is `(diag, 0)`.** Indices mod 5. Let `D` have `τ_(a,a+1) = τ_(a,a-1) = 1` and all else 0. Let `E` have only `h^a_(a+1,a+4) = 1` and `h^a_(a+3,a+4) = η`. Take `T_0 = D + εE` and use the perturbation remark with `K = (diag, 0)`. *Order of the choices:* the generic `k_ij`, then `η`, then `ε`, and in Step 2 `δ`, each small depending on the ones before.
Let `u = (B,A)` be in the kernel for `D`, with `E`-image in the image of `L_(R,D)`. As before `x = 0`, and (II) holds for `D`. The `E`-image has (I)-components given by the `h^k_ij B_kl`. For a pair `{p,q}` with remaining triple `{i,j,l}`: multiply the equation for `k = p` by `d^q`, the one for `k = q` by `d^p`, subtract, and sum over the triple. The `x` cancel, and the `c` cancel because `d^p`, `d^q` have sum 0:

    Σ_l ( d^q_l h^p_ij B_pl - d^p_l h^q_ij B_ql ) = 0.

For `{p,q} = {a,a+1}` only `η d B_(a,a+2)` survives, so `B_(a,a+2) = 0` for all `a`. For `{a,a+2}` the terms are `d B_(a,a+3)`, `η d' B_(a,a+1)` and a multiple of `B_(a+2,a+4) = 0`. So for `η -> 0` the conditions become `B_(a,a+2) = B_(a,a+3) = 0`, and it is enough that these together with (II) force `u` to be in `K`.
In column `l = 0` this means `b_2 = b_3 = 0`. The left side of (II) is `b_1` for `{1,2}`, `b_4` for `{3,4}` and 0 for `{1,3}, {3,2}, {2,4}, {4,1}`. These four edges are a cycle, so `v = 0`, then `b_1 = b_4 = 0`. The other columns are the same.

**Step 2: remove the diagonal.** Add `δT_1` to `T_0`. By Step 1 and the perturbation remark, now with `K` spanned by `(id,0)`, it is enough that for diagonal `B = diag(b)` the (III)-components of the `T_1`-term vanish only if `b` is constant; the image of `L_(R,T_0)` has none.
For five different indices let `T^(123|45)` be the third derivative of the linearised curvature of `h_45 = h_54 = x_1 x_2 x_3`. It has `T_(m; i4, j5) = -1/2` for `{m,i,j} = {1,2,3}`, all components with `45` as a pair vanish, and `T_4 = T_5 = 0`. For `B = diag(b)` its component with last pair `{3,4}` is `±(b_2 - b_1)/2`, and so on.
Let `T_1` be the sum of the five cyclic rotations. For the pair `{a,a+1}` exactly two rotations contribute, and with orientations taken into account the component is

    (1/2) ( b_(a+4) - 2 b_(a+3) + b_(a+2) ).

If this vanishes for all `a` mod 5, `b` is constant (look at a maximum). For `n > 5` sum over all 5-element subsets; their (III)-components are different, so `b` is constant on each of them. []

**Machine check.** An independent reader computed the ranks for this example modulo a prime, for random parameters. The kernels for `T_0` and `T_0 + δT_1` have dimension 5 and 1 for `n = 5`, 6 and 1 for `n = 6`, 7 and 1 for `n = 7`. So the rank for `n = 5` is 74.

## 4. Generic metrics separate points and frames

**Lemma 1.** *Let `n >= 5` and `h` in `O(n)`, `h ≠ 1, -1`. The codimension of `O(n)·Fix(h)` in `Curv` is larger than `n`.*

*Proof.* The set is the image of a manifold of dimension `dim(conjugacy class of h) + dim Fix(h)`. Let `ν` be the codimension of `Fix(h)`. We show `ν > n + dim(class)`.
Let `x_1, ..., x_n` be the eigenvalues of `h`. As a `GL(n)`-module `Curv` is `S_(2,2)`; so its weights are `x_i^2 x_j^2` (for `i<j`, once), `x_i^2 x_j x_k` (`i, j, k` different, `j<k`, once) and `x_i x_j x_k x_l` (all different, twice). `ν` is the number of weights different from 1. The class has dimension at most `d`. `h` and `-h` act in the same way on `Curv` and have classes of the same dimension.

*Case 1: 1 or -1 has multiplicity `m >= n/2`.* We may take 1. Let `k = n - m`, so `1 <= k <= m` and `m >= 3`. For each of the `k` other eigenvalues `x` the weights `x_i^2 x_i' x` and `x_i x_i' x_i'' x` with `x_i = x_i' = x_i'' = 1` equal `x ≠ 1`. So `ν >= k m(m-1) + 2k·C(m,3) = k m(m^2-1)/3`. The class has dimension at most `km + k(k-1)/2`.
For `m = 3` (`k = 2, 3`) the difference is at least `5k - k(k-1)/2 = 9, 12`, and `n = 5, 6`. For `m >= 4` it is at least `k( m(m^2-4)/3 - m/2 ) >= 14 k m/4 > m + k`.

*Case 2: all multiplicities are at most `n/2`, those of 1 and -1 less than `n/2`; `n >= 7`.* For given `i ≠ j` at most `floor(n/2)` of the `n-2` other `k` satisfy `x_i^2 x_j x_k = 1`. So `ν >= (1/2) n(n-1)(n - 2 - floor(n/2)) >= n(n-1) > n + d`.

*Case 3: the same, `n = 5`.* We need `ν >= 16`. Up to sign the eigenvalues are (a) `1, 1, -1, λ, 1/λ` or (b) `1, λ, 1/λ, μ, 1/μ`, with `λ, μ ≠ ±1`.
(a) Weights `x_i^2 λ^(±2)` with `x_i = ±1`: 6. With `x_i = 1`: `x_i^2·1·λ^(±1)`: 4, `x_i^2·1·(-1)`: 2, `x_i^2·(-1)·λ^(±1)`: 4. Together 16.
(b) `1·λ^(±2)`, `1·μ^(±2)`: 4. `x_i^2·1·x_i^(-1)` for the four others: 4. `x_i^2 μ μ^(-1)` and `x_i^2 λ λ^(-1)`: 4. The quadruples `1, λ, 1/λ, μ^(±1)` and `1, μ, 1/μ, λ^(±1)`, each twice: 8. Together 20.

*Case 4: the same, `n = 6`.* We need `ν >= 22`. The multiplicities of 1 and -1 are at most 2 and have an even sum. Here `λ, μ, κ ≠ ±1`.
(a) `1, 1, -1, -1, λ, 1/λ`: `x_i^2 λ^(±2)`: 8; `x_i^2 x_j λ^(±1)` with `x_i, x_j` real: 24. Together 32.
(b) two real eigenvalues `ε, ε'` and `λ^(±1), μ^(±1)`: `ε^2 x^2`, `ε'^2 x^2` for the four others `x`: 8; `ε^2 ε' x` and `ε'^2 ε x`: 8, as `x ≠ ±1`; `x^2 ε x^(-1)` and `x^2 ε' x^(-1)`: 8. Together 24.
(c) `λ^(±1), μ^(±1), κ^(±1)`: `x^2 y y^(-1)` for each `x` and each of the two other pairs: 12. For each `x` and each other pair `y, 1/y` the weights `x^2 x^(-1) y = xy` and `x/y` are not both 1, since `y^2 ≠ 1`: 12. Together 24. []

**Lemma 2.** *Let `n >= 5`. For a generic metric `g` on `M` every curvature tensor has stabilizer `{1,-1}`, and `P(M)/±1 -> Curv` is an embedding.*

*Proof.* The curvature at a point can be changed freely by changing the 2-jet of `g`, near finitely many different points independently. For given `R` and `v ≠ 0` the tensor `∇_v R` can be any element of `Curv`, by changing the 3-jet. So we may count dimensions, with Sard's theorem.
*Stabilizers.* A closed subgroup of `O(n)` larger than `{1,-1}` contains some `h ≠ ±1` of finite order. There are only countably many conjugacy classes of elements of finite order. By Lemma 1 the bad tensors lie in countably many images of manifolds of codimension larger than `n`; `M` has dimension `n`.
*Different points.* `R_y' = k R_y` with `y ≠ y'`, `k` in `O(n)` is a condition of codimension `D`, and `(y,y',k)` has dimension `2n + d`. `D = 50 > 20` for `n = 5`, and so on.
*Immersion.* It fails at a point only if `∇_v R = X R` for some `v` with `|v| = 1` and `X` in the Lie algebra (`v = 0` is excluded by the stabilizers). This is a condition of codimension `D` with `n + (n-1) + d < D` parameters. []

## 5. Attacks made on it

1. *Dimensions 4 and 3.* The count gives 20 equations for 40 unknowns at `n = 4`, so the method stops where it should; in dimension 3 there are different homogeneous metrics with the same curvature tensor (source on the page of the claim).
2. *Folds.* `f` is not assumed to be an immersion anywhere. A fold would need `df` singular at a limit of points where it is orthogonal.
3. *Constant curvature, curvature homogeneous spaces.* Excluded, as their tensors do not separate points.
4. *A second universal solution of `L = 0`.* Excluded by the explicit example, by hand and by machine.

## 6. Known before

With all derivatives of the curvature the statement is classical (Cartan's equivalence method; Olver 1995, Theorem 14.30). R. S. Kulkarni (*Curvature and metric*, 1970) and S.-T. Yau (*Curvature preserving diffeomorphisms*, 1974) study a given *diffeomorphism* that preserves sectional curvature through its own differential. Here no map is given, only the set of tensors, and the matching isometries of tangent spaces are not assumed to be the differential of `f`. Details and how far we know these sources: see the page of the claim.

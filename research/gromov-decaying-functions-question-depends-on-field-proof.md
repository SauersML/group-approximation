---
rg: 2
id: gromov-decaying-functions-question-depends-on-field-proof
kind: route
title: "Reals: generic partial isometries lose length along every long word, so their coefficients decay; ultrametric fields: reduce modulo the maximal ideal"
target: gromov-decaying-functions-question-depends-on-field
requires: []
---

The notation is that of the claim.

## Theorem B

A function `f ≠ 0` in `c_0(Γ, F)` takes its largest absolute value `|f|`, and only finitely often.

**A good basis.** Let `D ≠ 0` be finite-dimensional. Choose `f_1` in `D` and `g_1` in `Γ` with `|f_1(g_1)| = |f_1| = 1`; this is possible after scaling. Let `D_1 = { h in D : h(g_1) = 0 }`. Then `D = F f_1 ⊕ D_1`. For `x` in `F` and `h` in `D_1` the value of `x f_1 + h` at `g_1` is `x f_1(g_1)`, so `|x| <= |x f_1 + h|`, and then `|h| <= |x f_1 + h|` as well. Hence `|x f_1 + h| = max(|x|, |h|)`. Continue with `D_1`. The result is a basis `f_1, ..., f_n` of `D` with

    |x_1 f_1 + ... + x_n f_n| = max |x_i|.        (1)

**Reduction.** Let `D'` be the set of the functions that one gets from the `f` in `D` with `|f| <= 1` by reducing all values to `k`. They have finite support, since `|f(g)| = 1` holds only finitely often. By (1) the reductions of `f_1, ..., f_n` span `D'`; and they are independent, since a combination of norm less than 1 has all `|x_i| < 1`. So `dim D' = dim D`. Reduction commutes with translations and preserves inclusions. So `SD'` lies in `(SD)'`, and `dim SD' <= dim (SD)' = dim SD`.

**Consequences.** The first one is clear. For the second let `k_0` be a field in the ring of integers that maps onto `k`. A space `V` in `k_0[Γ]` gives `FV` in `F[Γ]` with `dim FV = dim V` and `dim S(FV) = dim SV`. So the profile of `k[Γ]` is at least that of `F[Γ]`; this is at least that of the larger space `c_0(Γ, F)`; and this is at least that of `k[Γ]` by the theorem. For the third let `Γ` be left-orderable. Then the profiles of `k[Γ]` and `F[Γ]` are both equal to that of the finite subsets (Gromov, Section 3), and that of `c_0(Γ, F)` lies between them. ∎

## Theorem A

Let `a, b` be the free generators. A *letter* is one of `a, b, a^-1, b^-1`. A reduced word is written `w = s_m ... s_1` and acts from the right to the left.

### Step 1. Partial isometries that no long word respects

Let `N >= 2`, `m = 3N + 2`, `d = 3m`, `k = Nd`. Let `W` be a subspace of `R^k` of codimension `d`, and `P` the orthogonal projection onto `W`. For a pair `X = (X_a, X_b)` of orthogonal `k x k` matrices let

    A_a = X_a P,   A_b = X_b P,   A_(a^-1) = P X_a^-1,   A_(b^-1) = P X_b^-1,      T_w = A_(s_m) ... A_(s_1).

Each `A_s` is a partial isometry, and `A_(s^-1)` is its adjoint.

**Lemma.** *For almost every `X` in `O(k)^2` we have `‖T_w‖ < 1` for all reduced words `w` of length `m`.*

*Proof.* There are finitely many `w`; fix one. Write `X_(s^-1) = X_s^-1`. If `‖T_w‖ = 1`, there is a unit vector `x_0` that no step makes shorter. With `x_i = X_(s_i) x_(i-1)` this means that for each `i` the *source* of step `i` lies in `W`. The source is `x_(i-1)` if `s_i` is `a` or `b`, and it is `x_i` if `s_i` is `a^-1` or `b^-1`. Let `Z` be the set of all pairs `(x_0, X)` with this property, `x_0` a unit vector. It is semialgebraic, and so is its projection to `O(k)^2`, whose dimension is not larger. So it is enough to show `dim Z < dim O(k)^2`.

Fix `x_0` and reveal `X` along the path. Suppose that `x_0, ..., x_(i-1)` are linearly independent. Before step `i` the matrix `X_(s_i)` is known exactly on the span `K` of certain `x_j`. All of them have `j <= i-2`: that `x_(i-1)` is among them would mean that step `i-1` was made with the letter `s_i^-1`, and `w` is reduced. So `q = dim K <= i-1`, and `x_(i-1)` is not in `K`. The matrices with these values on `K` form a homogeneous space of `O(k-q)`. Under it `x_i` runs through `c + rQ`, where `Q` is the unit sphere of the orthogonal complement `U` of `X_(s_i) K`, `dim U = k - q`, and `r > 0`; all fibres of this map have the same dimension. There are two kinds of conditions on `x_i`.

- *Source:* `x_i` lies in `W`. As `dim (U ∩ W) <= k - d`, the points of `Q` that satisfy this form a sphere of dimension at most `k - d - 1`, a single point, or nothing. As `k - d - 1 >= 0`, the codimension in `Q` is at least `d - q >= d - m`.
- *Coincidence:* `x_i` lies in the span of `x_0, ..., x_(i-1)`. The unit vectors in this span form a sphere of dimension `i - 1`. So the codimension is at least `(k - q - 1) - (i - 1) >= k - 2m`.

Up to the first coincidence each step enlarges the subspace on which one of the two matrices is known by exactly one dimension. So the dimension of what is still free depends only on `w` and `i`, not on the earlier choices, and the codimensions of conditions at different steps add up. Divide `Z` according to the first step `i` with a coincidence.

- *There is none.* Each of the `m` steps has a source, and each `x_j` is the source of at most two steps. So at least `m/2 - 1` of the vectors `x_1, ..., x_m` are sources. The codimension is at least `(m/2 - 1)(d - m) = (3N/2)(2d/3) = k`. The unit vectors `x_0` have only dimension `k - 1`.
- *`i = 1`.* Then `x_1 = x_0` or `x_1 = -x_0`, which has codimension `k - 1`. The source of step 1 is one of the two, so `x_0` lies in `W`. Such unit vectors have dimension `k - d - 1 < k - 1`.
- *`i >= 2`.* The source of step 1 is `x_0` or `x_1`. If it is `x_0`, the unit vectors `x_0` have dimension `k - d - 1`, and the codimension is at least `k - 2m > k - d - 1`. If it is `x_1`, step 1 costs `d` (here `q = 0`) and step `i` at least `k - 2m`, together more than `k - 1`.

In each case the dimension of this part of `Z` is less than `dim O(k)^2`. ∎

### Step 2. Exponential decay

Fix an `X` as in the Lemma, and let `κ < 1` be the largest `‖T_w‖` with `w` reduced of length `m`. If `uv` is reduced as it stands, `T_(uv) = T_u T_v`. So `‖T_w‖ <= κ^j` for all reduced words `w`, where `j` is the integer part of `|w|/m`.

### Step 3. A representation

Let `D = R^k`. For a letter `s` let `D_s` be the initial space of `A_s`, of codimension `d` in `D`, and `N_s` its orthogonal complement in `D`. Let `H` be the orthogonal sum of `D` and of one copy `w N_s` of `N_s` for each reduced word `w ≠ 1`, where `s` is the first letter of `w` to act, that is, the one on the right.

A letter `s` acts on `H` as follows. On `D_s` it is `A_s`. It maps `x` in `N_s` to `sx` in the copy `s N_s`. It maps `wx` to `(sw)x` if `sw` is reduced. If `w = s^-1 w'`, it maps `wx` to `w'x`, which for `w' = 1` is the vector `x` of `N_(s^-1)` in `D`.

The image of `D` is `A_s D_s ⊕ s N_s`, and `N_(s^-1)` is the orthogonal complement of `A_s D_s` in `D`. So `s` acts as an orthogonal map of `H` onto `H`, and `s^-1` acts as its inverse. As `F_2` is free, this is an orthogonal representation. If a reduced word acts on a vector of `D`, a part that has left `D` never comes back. So for `x, y` in `D` and every reduced word `w`

    <wx, y> = <T_w x, y>.        (2)

### Step 4. `D` is almost invariant

Let `S` be a finite set in `F_2` with `1` in `S`. For `g` in `F_2` the vectors of `D` that stay in `D` along the reduced word of `g` form a space of codimension at most `|g| d`. So `gD` adds at most `|g| d` dimensions to `D`, and with `C = Σ_(g in S) |g|`

    dim SD <= k + C d = (1 + C/N) dim D.

### Step 5. Functions

Let `y_1, ..., y_k` be an orthonormal basis of `D`, and for `x` in `H` let `J_i(x)(g) = <g^-1 x, y_i>`. Then `J_i(hx)(g) = J_i(x)(h^-1 g)`. So `J = (J_1, ..., J_k)` commutes with `F_2`. It is injective on `D`; look at `g = 1`. By (2) and Step 2 the functions `J_i(x)` with `x` in `D` decay exponentially, and so do their translates.

Let `L` be the space of all real functions on `F_2` with exponential decay, and `E_0 = J(D)`, a subspace of `L^k`. Then `dim E_0 = k` and `dim SE_0 = dim J(SD) <= (1 + C/N) dim E_0`.

### Step 6. One copy

Let `E ≠ 0` be a finite-dimensional subspace of `L_1 ⊕ L_2`, where `F_2` acts on both. Let `E_1` be the intersection of `E` with `L_1`, and `E_2` its projection to `L_2`. Then `dim E = dim E_1 + dim E_2`. Also `SE ∩ L_1` contains `SE_1`, and `SE` projects onto `SE_2`, so `dim SE >= dim SE_1 + dim SE_2`. Hence one of `E_1, E_2` is not 0 and has a quotient `dim SE_j / dim E_j` that is at most `dim SE / dim E`.

Apply this `k - 1` times to `E_0` in `L^k`. The result is a space `E ≠ 0` in `L` with `dim SE <= (1 + C/N) dim E`. As `N` can be chosen after `S` and `ε`, this proves Theorem A. For complex functions take `E ⊗ C`. ∎

## The Corollary

*`c_p > 1`.* By Gromov's theorem there are a finite set `S'` and a `c > 0` with `dim S'D >= (1 + c) dim D` for all finite-dimensional `D` in `l^p(F_2, R)`. As `S` generates `F_2` and contains 1, `S'` lies in some power `S^j`. Let `dim SD = (1 + ε) dim D`. Then `SD = D + V` with `dim V = ε dim D`, so `S^(i+1) D = S^i D + S^i V` and `dim S^(i+1) D <= dim S^i D + |S^i| ε dim D`. Adding up, `(1 + c) dim D <= dim S^j D <= (1 + ε Σ_(i<j) |S^i|) dim D`. So `ε >= c / Σ_(i<j) |S^i|`, which does not depend on `D`.

*`c_p -> 1`.* Let `ε > 0`, and let `E` be the space of Theorem A for `S` and `ε`. There are finitely many functions in a basis of `E`, each at most `C q^|g|` with a `q < 1`, and there are at most `4 · 3^(n-1)` elements of length `n`. So `E` lies in `l^p` for all `p` with `3 q^p < 1`, and `c_p <= 1 + ε` for these `p`. ∎

## The remark on fast decay

Let `R<<x, y>>` be the ring of formal power series in two variables that do not commute, and let `J` be the homomorphism from the group algebra with `J(a) = 1 + x`, `J(b) = 1 + y`. For `|g| = L` the coefficient of a monomial of degree `n` in `J(g)` is at most `C(L + n - 1, n)` in absolute value, and there are at most `4 · 3^(L-1)` such `g`. So for `|f(g)| <= C q^|g|` with `q < 1/3` the series `J(f) = Σ f(g) J(g)` converges in each coefficient, and `J(af) = (1 + x) J(f)`, `J(bf) = (1 + y) J(f)`.

*`J(f) = 0` implies `f = 0`.* For matrices `A, B` in `U(N)` let `f(A, B) = Σ f(g) g(A, B)`, where `g(A, B)` is the word `g` in `A, B`. Since `3q < 1`, the series still converges absolutely if `A, B` and their inverses have norm at most `1 + δ`, for a small `δ > 0`. So `f(A, B)` is an analytic function in a neighbourhood of `U(N)^2`. Near `(1, 1)` its Taylor series is `J(f)` with `x = A - 1`, `y = B - 1`. So it vanishes near `(1, 1)`, and on all of `U(N)^2`, which is connected. Suppose `f(g_0) ≠ 0`. Choose a ball that contains `g_0` such that the sum of `|f|` outside of it is less than `|f(g_0)|`, and a finite quotient of `F_2` in which the elements of the ball stay different. In its regular representation one matrix coefficient of `f(A, B)` is the sum of `f` over all `g` with the same image as `g_0`, and this is not 0. Contradiction.

*The inequality.* `SD` contains `(a - 1)D` and `(b - 1)D`. `J` maps them injectively onto `x J(D)` and `y J(D)`. A series in the first one has only monomials that begin with `x`, in the second one only monomials that begin with `y`. So their sum is direct, and `dim SD >= 2 dim D`.

*Fixed `q < 1`.* All functions with `|f(g)| <= C q^|g|`, for any `C`, lie in `l^p` if `3 q^p < 1`. So `c(q) >= c_p > 1` for the symmetric set of the Corollary. For `S = {1, a, b}` put `S_1 = {1, a, b, a^-1, b^-1}`. If `dim SD = (1 + ε) dim D`, then `a^-1 D` adds to `D` as many dimensions as `D` adds to `aD`, which is at most `ε dim D`, and the same for `b`. So `dim S_1 D <= (1 + 3ε) dim D`, and `ε >= (c_p - 1)/3`. ∎

## The remarks on the class of groups in Question 1

Here the functions are in `c_0(Γ, R)`. *Amenable groups.* There is a finite set `A ≠ ∅` with `|SA| <= (1 + ε)|A|`; take all functions that vanish outside `A`. *Subgroups.* Let `Λ` be a subgroup of `Γ`, `S` in `Λ`, and `E` a space of decaying functions on `Γ`. As a `Λ`-space the functions on `Γ` are the product of the functions on the cosets `Λt`. Since `E` is finite-dimensional, it is mapped injectively to finitely many of them. Then Step 6 gives a space on one coset. *Direct products.* Take `E ⊗ E'`, functions `f(g) f'(h)`; the ratio for `S x S'` is at most the product of the two ratios. *Increasing unions.* A finite `S` lies in one of the groups; extend functions by 0.

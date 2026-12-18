---
rg: 2
id: smooth-joining-rules-are-additions-on-tori-proof
kind: route
title: "The derivative of time, seen from two independent points, is constant; so the rules preserve a frame, and a compact group is transitive"
target: smooth-joining-rules-are-additions-on-tori
requires: []
---

The setting is that of the claim page. `T` stands for the diffeomorphisms of `X`, `Y` and `Z`. The law of `f(x, z)` for independent `x, z` is an invariant probability measure `ν` on `Y`. It has full support, and `(Y, T)` is weakly mixing, as a factor of the product of `X` and `Z`. Products of weakly mixing systems are weakly mixing, so they are ergodic. The three manifolds are connected: `T` permutes the finitely many components of each, some power of `T` fixes them all, and this power is ergodic. They have the same dimension `n`, because the partial derivatives of `f` are invertible.

**(0)** *Let `(W, S)` be weakly mixing, `E` a real vector space of finite dimension, `Λ` a linear map of `E`, and `h : W → E` bounded and measurable with `h∘S = Λh`. Then `h` is constant almost everywhere.* Proof. The functions `ℓ∘h`, for linear forms `ℓ`, form a space of finite dimension in `L²(W)` that `S` maps into itself. So it is spanned by eigenfunctions, and these are constant.

## Step 1. A cocycle that two independent points share is constant

**Lemma.** Let `X, Z` be compact metric spaces with homeomorphisms `T` that are weakly mixing for invariant probability measures `μ, ζ` with full support. Let `E` be a continuous vector bundle of rank `n` over `X`, and `E'` one over `Z`. Let `A(x) : E_x → E_(Tx)`, `A'(z) : E'_z → E'_(Tz)` and `B(x, z) : E'_z → E_x` be linear isomorphisms that depend continuously on the points, with

`A(x) B(x, z) = B(Tx, Tz) A'(z)` for all `x, z`.

Then there are continuous frames `F(x) : R^n → E_x` and `F'(z) : R^n → E'_z` and a matrix `M` with

`B(x, z) = F(x) F'(z)^(-1)`, `A(x) = F(Tx) M F(x)^(-1)`, `A'(z) = F'(Tz) M F'(z)^(-1)`.

Proof, by induction on `n`. For `n = 0` there is nothing to show.

**(1.1) Closed paths are unipotent.** For `x_0, x_1, ..., x_(k-1) ∈ X` and `z_1, ..., z_k ∈ Z` put `x_k = x_0` and

`q = B(x_0, z_1) B(x_1, z_1)^(-1) B(x_1, z_2) B(x_2, z_2)^(-1) ... B(x_(k-1), z_k) B(x_k, z_k)^(-1)`,

a linear map of `E_(x_0)`. By the assumption `A(x_0) q A(x_0)^(-1)` is the map that belongs to the points `Tx_i, Tz_i`. So the characteristic polynomial of `q` is a continuous function on `X^k × Z^k` that is invariant under `T`. The product is ergodic and has full support, so this function is constant. If all `z_i` are equal, then `q = 1`. So the characteristic polynomial is always `(t - 1)^n`.

**(1.2) A common part.** For given `x` the maps `q` with `x_0 = x`, for all `k`, form a group `H_x`. All its elements are unipotent. By a theorem of Kolchin the space `V_x ⊂ E_x` of the vectors that `H_x` fixes is not 0. We have `A(x)H_xA(x)^(-1) = H_(Tx)`, so `A(x)V_x = V_(Tx)`. Let `V'_z = B(x, z)^(-1)V_x`. This doesn't depend on `x`: for `v ∈ V_x` and another point `x_1` the vector `B(x_1, z)B(x, z)^(-1)v` is fixed by `H_(x_1)`, since these groups are conjugate by this map. Fix a point `z_0` and a basis of `V'_(z_0)`, and let `F_1(x)` be its image under `B(x, z_0)`, a continuous frame of `V`. Let `F_1'(z) = B(x, z)^(-1)F_1(x)`. This doesn't depend on `x` either: `F_1(x_1) = B(x_1, z_0)B(x, z_0)^(-1)F_1(x) = B(x_1, z)B(x, z)^(-1)F_1(x)`, because the closed path `x, z_0, x_1, z` fixes `F_1(x)`. So `B(x, z)F_1'(z) = F_1(x)`. The matrix of `A(x)` in the frames `F_1(x)`, `F_1(Tx)` is equal to that of `A'(z)` in `F_1'(z)`, `F_1'(Tz)`, for all `x` and `z`. So both are one constant matrix `M_1`.

**(1.3) The rest.** By induction the lemma holds for the bundles `E/V` and `E'/V'`, with frames `F_2, F_2'` and a matrix `M_2`. Lift these frames continuously to `E` and `E'`. In the frames `(F_1, F_2)` and `(F_1', F_2')`

`A = [M_1, a(x); 0, M_2]`, `A' = [M_1, a'(z); 0, M_2]`, `B = [1, b(x, z); 0, 1]`,

with continuous `a, a', b`, and the assumption says

`M_1 b(x, z) + a(x) = a'(z) + b(Tx, Tz) M_2`.  (∗)

Let `b_1(x) = ∫b(x, z)dζ(z)` and `b_2(z) = ∫b(x, z)dμ(x)`. We integrate (∗) over `z` and over `x`:

`a(x) = c' + b_1(Tx)M_2 - M_1b_1(x)`, `a'(z) = c + M_1b_2(z) - b_2(Tz)M_2`,

where `c' = ∫a'dζ` and `c = ∫a dμ`. Replace the frame `F_2(x)` by `F_2(x) + F_1(x)b_1(x)`, and `F_2'(z)` by `F_2'(z) - F_1'(z)b_2(z)`. Then `a` becomes the constant `c'`, `a'` becomes the constant `c`, and `b(x, z)` becomes `b_3(x, z) = b(x, z) - b_1(x) - b_2(z)`. Now (∗) says `M_1b_3 + c' = c + (b_3∘T)M_2`. Let `β` be the mean of `b_3`. Then `M_1β + c' = c + βM_2`, and the difference is `(b_3 - β)∘T = M_1(b_3 - β)M_2^(-1)`. By (0) `b_3 - β` is constant, so it is 0. So `b_3 = β` everywhere, by continuity. Replace `F_2'(z)` once more, by `F_2'(z) - F_1'(z)β`. Then `B = 1` in the new frames, and by the assumption `A` and `A'` have the same matrix at all points, a constant `M`. ∎

## Step 2. The derivative of the rule

Let `f_x(x, z) : T_xX → T_yY` and `f_z(x, z) : T_zZ → T_yY` be the partial derivatives of `f` at `(x, z)`, with `y = f(x, z)`. They are invertible. Let `DT` be the derivative of `T` on each of the three manifolds. We differentiate `T(f(x, z)) = f(Tx, Tz)`:

`DT(y) f_x(x, z) = f_x(Tx, Tz) DT(x)`, `DT(y) f_z(x, z) = f_z(Tx, Tz) DT(z)`.

- So `B = f_x^(-1)f_z`, a map from `T_zZ` to `T_xX`, satisfies the assumption of the lemma, with `A = DT` on `X` and `A' = DT` on `Z`. We get continuous frames `F_X` and `F_Z` with `f_x^(-1)f_z = F_X(x)F_Z(z)^(-1)`, and `DT(x) = F_X(Tx)MF_X(x)^(-1)`.
- For given `x` the map `z ↦ f(x, z)` is bijective. So `f_x(x, z)^(-1)`, a map from `T_yY` to `T_xX`, is a continuous function of `(x, y)`. It satisfies the assumption of the lemma on `X × Y`. We get continuous frames `F` of `X` and `F_Y` of `Y` with `f_x^(-1) = F(x)F_Y(y)^(-1)`, and `DT(x) = F(Tx)M'F(x)^(-1)`, `DT(y) = F_Y(Ty)M'F_Y(y)^(-1)`.
- The matrix `N(x) = F_X(x)^(-1)F(x)` satisfies `N(Tx) = MN(x)M'^(-1)`. By (0) and continuity it is constant. So we may replace `F_Y` by `F_YN^(-1)` and get `f_x^(-1) = F_X(x)F_Y(y)^(-1)`. Then `f_z = f_xF_X(x)F_Z(z)^(-1)`, and

**(2.1)** `f_x(x, z) = F_Y(y)F_X(x)^(-1)` and `f_z(x, z) = F_Y(y)F_Z(z)^(-1)`, where `y = f(x, z)`. And `DT(y) = F_Y(Ty)M_YF_Y(y)^(-1)` with a constant matrix `M_Y`.

## Step 3. A compact group

Let `φ_x : Z → Y` be the diffeomorphism `z ↦ f(x, z)`. By (2.1) its derivative is `F_Y(φ_x(z))F_Z(z)^(-1)`. So `k = φ_xφ_(x')^(-1)` satisfies

**(3.1)** `Dk(y)F_Y(y) = F_Y(ky)` for all `y ∈ Y`.

Let `K` be the group of all `C^1` diffeomorphisms `k` of `Y` with (3.1).

- **`K` is compact.** Take the continuous Riemannian metric on `Y` for which the frame `F_Y` is orthonormal everywhere. The elements of `K` preserve the lengths of curves, so they are isometries of the metric space `Y`. So every sequence in `K` has a subsequence for which `k_j` and `k_j^(-1)` converge uniformly. The derivatives `F_Y(k_jy)F_Y(y)^(-1)` then converge uniformly too. So the limit is a `C^1` diffeomorphism with (3.1).
- **`K` is transitive.** `φ_xφ_(x')^(-1)` carries `f(x', z)` to `f(x, z)`, and for given `z` the point `f(x, z)` runs through all of `Y`.
- **`K` acts freely.** Let `K_y` be the stabiliser of `y`. By (3.1) its elements have the derivative 1 at `y`. Let `c` be a `C^1` chart with values in `R^n` on a small ball around `y` for the metric above; `K_y` maps this ball to itself. Let `c_1(u) = ∫c(ku)dk` be the mean over the Haar measure of `K_y`. Then `c_1` is defined near `y`, is `C^1`, and has the same derivative at `y` as `c`. So it is injective near `y`. And `c_1(ku) = c_1(u)` for `k ∈ K_y`, so `ku = u` for all `u` near `y`. This holds at every fixed point of `k`. So the set of the fixed points of `k` is open and closed. As `Y` is connected, `k = 1`.
- **`T` normalizes `K`.** By (2.1) the derivative of `TkT^(-1)` maps `F_Y(y)` to `F_Y(TkT^(-1)y)M_YM_Y^(-1)`, for `k ∈ K`.

So `Y` is homeomorphic to `K`, a compact connected group that is a manifold, so a Lie group. And `T(ky) = σ(k)T(y)` with the automorphism `σ(k) = TkT^(-1)` of `K`.

## Step 4. The group is a torus

Let `C` be the centre of `K`. The group `K/C` is a compact Lie group with trivial centre, and it has a metric that is invariant under translations from both sides and under all automorphisms, given by the Killing form. So `T` acts on the space `C\Y ≅ K/C` by an isometry. As `T` is weakly mixing, this space is a point. So `K` is abelian, and it is a torus `R^n/Z^n`.

A continuous action of a Lie group by `C^1` diffeomorphisms is `C^1` in both variables (Bochner and Montgomery). So for `y_0 ∈ Y` the map `K → Y`, `k ↦ ky_0`, is `C^1`. Its derivative is injective: `K` is abelian, so a vector in the kernel at one point of `K` is in the kernel at every point, and its one-parameter group would fix `y_0`. So it is a `C^1` diffeomorphism, and we use it to identify `Y` with `R^n/Z^n`. The elements of `K` are the translations. So `T(y) = σ(y) + t` with an automorphism `σ` and a `t`.

Fix `x_0` and let `z' = φ_(x_0)(z)`. Then `f(x, z) = ξ(x) + z'` with `ξ(x) = φ_xφ_(x_0)^(-1) ∈ K`. The map `x ↦ ξ(x) = f(x, z) - z'` is a `C^1` diffeomorphism from `X` to `Y`. **In the coordinates `x' = ξ(x)` and `z'` the rule is `y = x' + z'`.** From `T(ξ(x) + z') = ξ(Tx) + φ_(x_0)(Tz)` it follows that `T` is also on `X` and on `Z`, in these coordinates, the automorphism `σ` followed by a translation.

`σ` has no root of unity as an eigenvalue. Otherwise some power `σ^r` fixes a nontrivial character `χ`, and `χ(T^ry) = χ(y)χ(t_r)` for a `t_r`, so `χ` is an eigenfunction of `T^r`, which is weakly mixing for the measure `ν` with full support. So `σ - 1` is surjective on the torus, each of the three maps `T` has a fixed point, and we can move the origins of `X` and `Z` to such points. Then the sum of the two origins is a fixed point in `Y`, and `T = σ` on all three. By Kronecker's theorem on algebraic integers `σ` has an eigenvalue of absolute value above 1, if `n > 0`. This proves part 1.

## Step 5. Independence gives the Haar measure

Let `x` and `z` be independent with the laws `μ` and `ζ`, and let `y = f(x, z)` be independent of `z`. We use the coordinates of part 1, so `y = x + z`. Let `χ` be a character of the torus that isn't trivial. As `χ(x) = χ(y)χ(z)^(-1)`,

`E[χ(x)] = E[χ(y)] · E[χ(z)^(-1)] = E[χ(x)] · E[χ(z)] · E[χ(z)^(-1)] = E[χ(x)] · |E[χ(z)]|²`.

The first equality uses that `y` and `z` are independent, the second one that `x` and `z` are.

If `|E χ(z)| = 1`, then `χ` is constant on the support of `ζ`, which is the whole torus, and this is false. So `E χ(x) = 0` for all these `χ`, and `μ` is the Haar measure. Then `ν` is the Haar measure too. If `y` is also independent of `x`, then in the same way `ζ` is the Haar measure. The entropy of `σ` for the Haar measure is the sum of `log|λ|` over the eigenvalues `λ` with `|λ| > 1`, so it is positive if `n > 0`. This proves part 2. ∎

## Where the assumptions are used

- *Weak mixing* is used at the beginning, for the connectedness, in (0), in (1.1) and in Step 4.
- *Full support* is used to pass from almost all points to all points: in (1.1), in particular for the points with equal `z_i`, wherever (0) is used together with continuity, and in Step 4. It is also used for the connectedness and in Step 5.
- *That any two of the points determine the third* is used in Step 2, for the frame on `Y`, and in Step 3, for the transitivity.
- *Pairwise independence* is used only in Step 5. Conversely, if `μ` and `ζ` are the Haar measures of the torus, then `x, y, z` are independent in pairs.

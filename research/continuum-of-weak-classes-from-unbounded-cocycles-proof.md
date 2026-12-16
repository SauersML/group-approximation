---
rg: 2
id: continuum-of-weak-classes-from-unbounded-cocycles-proof
kind: route
title: The norm of a Koopman operator varies continuously with the parameter t of exp(-t|b|^2), and its slope at 0 is minus the squared distance of b from the coboundaries
target: continuum-of-weak-classes-from-unbounded-cocycles
requires: []
---

`Γ` is a nonamenable countable group. A *weight* is a function `m : Γ -> (0,1)` with sum 1 and `m(g) = m(g^{-1})` for all `g`. For a function `f` on `Γ` let `m(f) = Σ m(g)f(g)`; `m^n` is the `n`-th convolution power. For a unitary representation `σ` let `σ(m) = Σ m(g)σ(g)`, a self-adjoint operator. Let `ρ(m) = ‖λ(m)‖`; it is less than 1, as `Γ` is not amenable. Since `m(e) > 0`, the spectrum of `σ(m)` lies in `[-1 + 2m(e), 1]`. If `σ` has no almost invariant vectors, then `‖σ(m)‖ < 1`, because all `m(g)` are positive.

For an action `a` let `κ_0^a` be its Koopman representation on the functions with integral 0, and `N_m(a) = ‖κ_0^a(m)‖`. If `a ≼ b`, then `κ_0^a` is weakly contained in `κ_0^b` (arXiv:1611.07921v5, Proposition 4.1). So

(1) `a ≼ b` implies `N_m(a) <= N_m(b)` for every weight `m`.

If `N_m(a) < 1`, then `a` is strongly ergodic.

## 1. Positive definite functions with values in [0,1]

Let `φ : Γ -> [0,1]` be positive definite with `φ(e) = 1`. Let `π_φ` be its cyclic representation, with cyclic vector `ξ`. As `φ` is real, `π_φ` is the complexification of an orthogonal representation.

**Lemma 1.** `‖π_φ(m)‖ = r_m(φ)`, where `r_m(φ) = sup_n m^{2n}(φ)^{1/2n} = lim_n m^{2n}(φ)^{1/2n}`.

*Proof.* The numbers `m^{2n}(φ) = <π_φ(m)^{2n}ξ, ξ>` are the even moments of a probability measure on `[-1,1]`. So `m^{2n}(φ)^{1/2n}` does not decrease with `n`, and it is at most `‖π_φ(m)‖`. For `g, h ∈ Γ` we have, since `φ >= 0`,

`<π_φ(m)^{2n}π_φ(g)ξ, π_φ(h)ξ> = Σ_x m^{2n}(x)φ(h^{-1}xg) <= m^{2n+2}(φ)/(m(h^{-1})m(g))`,

because `m^{2n+2}(h^{-1}xg) >= m(h^{-1})m^{2n}(x)m(g)`. So for each `η` in the span of the vectors `π_φ(g)ξ` there is a constant `C_η` with `<π_φ(m)^{2n}η, η> <= C_η m^{2n+2}(φ)`. The spectral measure of `η` is therefore supported in `[-r_m(φ), r_m(φ)]`. These `η` are dense. ∎

Let `a_φ` be the Gaussian action of the orthogonal representation `σ_φ` with complexification `π_φ ⊕ λ`. It is free, since it has the Gaussian action of `λ`, a Bernoulli shift, as a factor.

**Lemma 2.** `N_m(a_φ) = max(ρ(m), r_m(φ))`.

*Proof.* `κ_0^{a_φ}` is the sum of the symmetric powers `Sym^n(π_φ ⊕ λ)`, `n >= 1`. So it contains `π_φ ⊕ λ`, and it is contained in the sum of all tensor products of `n >= 1` factors `π_φ` or `λ`. A product with a factor `λ` is a multiple of `λ`. In `π_φ^{⊗n}` consider vectors `η = π_φ(g_1)ξ ⊗ ... ⊗ π_φ(g_n)ξ` and `η'`, with elements `h_i`. Then `<x η, η'> = Π φ(h_i^{-1}xg_i)` lies between 0 and `φ(h_1^{-1}xg_1)`. So the proof of Lemma 1 gives `‖π_φ^{⊗n}(m)‖ <= r_m(φ)`. ∎

## 2. The family exp(-tψ)

Let `b_1, ..., b_k` be cocycles for orthogonal representations `π_1, ..., π_k`, and `ψ_i(g) = ‖b_i(g)‖^2`. For `t ∈ [0,∞)^k` let `φ_t = exp(-Σ t_iψ_i)`. By Schoenberg's theorem it is positive definite. Let `r_m(t) = r_m(φ_t)`.

**Lemma 3.** `log r_m` is a convex function on `[0,∞)^k`, it does not increase in any variable, `r_m(0) = 1`, and `r_m(t) -> 1` for `t -> 0`.

*Proof.* Hölder's inequality gives `m^{2n}(φ_{(1-θ)t+θu}) <= m^{2n}(φ_t)^{1-θ} m^{2n}(φ_u)^θ`. So `(1/2n) log m^{2n}(φ_t)` is convex, and so is the supremum over `n`. It is finite, as `r_m(t) >= m(e)`. Each `m^{2n}(φ_t)` is continuous in `t`, by dominated convergence. So `r_m` is a supremum of continuous functions, and `liminf_{t -> 0} r_m(t) >= r_m(0) = 1`. ∎

For a cocycle `b` with representation `π` on `H` and a weight `m` with `m(‖b‖^2) < ∞` let

`e_b(m) = inf_{c ∈ H} Σ_g m(g)‖b(g) + π(g)c - c‖^2`.

*Credit.* Much of this section is known. Arano, Isono and Marrakchi (arXiv:1911.04272) have Lemma 1 for the function `exp(-tψ)` (Theorem 6.7(i) and Proposition A.11), Lemma 3 for one cocycle (Theorem 6.7(iii)), the lower bound in Proposition 4(b) (Theorem 6.7(ii)), and `r_m(exp(-tψ)) < 1` for `t > 0` (Corollary 6.8). The representation `τ_s` used below is conjugate to the Koopman representation of a nonsingular Gaussian action, by Marrakchi and Vaes (arXiv:2006.07238, Lemma 2.2). We give complete proofs, since the proof of Theorem 2 needs the exact slope.

**Proposition 4.** Let `π` be an orthogonal representation whose Gaussian action has spectral gap, `b` a cocycle for `π`, `ψ = ‖b‖^2`, and `m` a weight with `m(ψ) < ∞`. Then
- (a) `e_b(m) > 0` if `b` is unbounded;
- (b) `(1/t) log r_m(exp(-tψ)) -> -e_b(m)` for `t -> 0`.

*Proof of (a).* Let `X` be the space of the Gaussian action and `κ_0` its Koopman representation on the functions with integral 0. It contains `π`, so `‖π(m)‖ <= ‖κ_0(m)‖ < 1`. For `c ∈ H`

`Σ m(g)‖π(g)c - c‖^2 = 2<(1 - π(m))c, c> >= 2(1 - ‖π(m)‖)‖c‖^2`.

So the map that sends `c` to the family `(π(g)c - c)_g`, in the `ℓ^2`-sum of copies of `H` with weights `m(g)`, has closed range. If `e_b(m) = 0`, then `b(g) = c - π(g)c` for some `c`, and `b` is bounded.

*Proof of (b), lower bound.* By the closed range the infimum in `e_b(m)` is attained at some `c`. Let `b'(g) = b(g) + π(g)c - c`. The derivative at the minimum is 0, so `Σ m(g)<b'(g), π(g)f - f> = 0` for all `f ∈ H`. As `π(g)^{-1}b'(g) = -b'(g^{-1})` and `m` is symmetric, this says `-2<Σ m(g)b'(g), f> = 0`. So `Σ m(g)b'(g) = 0`. Hence in `b'(g_1...g_n) = Σ_i π(g_1...g_{i-1})b'(g_i)`, with independent `g_i` of law `m`, the terms are orthogonal in the mean, and `m^n(‖b'‖^2) = n m(‖b'‖^2) = n e_b(m)`. As `b - b'` is bounded, `m^n(ψ)/n -> e_b(m)`. By Jensen's inequality `m^{2n}(exp(-tψ)) >= exp(-t m^{2n}(ψ))`. So `log r_m(exp(-tψ)) >= -t m^{2n}(ψ)/2n` for all `n`, and therefore `log r_m(exp(-tψ)) >= -t e_b(m)`.

*Proof of (b), upper bound.* For `ξ ∈ H` let `x(ξ)` be the Gaussian variable on `X` that belongs to `ξ`, with variance `‖ξ‖^2`, and let `κ` be the Koopman representation on `L^2(X)`, so that `κ(g)x(ξ) = x(π(g)ξ)`. For `s > 0` let

`τ_s(g)f = exp(i s x(b(g))) κ(g)f`.

The cocycle identity shows that `τ_s` is a unitary representation. Its coefficient at the constant function 1 is `exp(-s^2 ψ(g)/2)`. So `r_m(exp(-tψ)) <= ‖τ_s(m)‖` for `t = s^2/2`, by Lemma 1. We show

(2) `liminf_{s -> 0} (1 - ‖τ_s(m)‖)/s^2 >= e_b(m)/2`.

Then `log r_m(exp(-tψ)) <= r_m(exp(-tψ)) - 1 <= -t e_b(m) + o(t)`, as claimed.

Suppose that (2) fails. Then there are `s_n -> 0` and `ε > 0` with `1 - ‖τ_{s_n}(m)‖ <= s_n^2(e_b(m)/2 - ε)`. For large `n` the norm belongs to the upper end of the spectrum, because the spectrum lies in `[-1 + 2m(e), 1]`. So there are unit vectors `f_n ∈ L^2(X)` such that, with `τ_n = τ_{s_n}`,

(3) `(1/2)Σ_g m(g)‖τ_n(g)f_n - f_n‖^2 = 1 - <τ_n(m)f_n, f_n> <= s_n^2(e_b(m)/2 - ε/2)`.

In the following `C` is a constant that does not depend on `n` and may change.

*The absolute value.* We have `| κ(g)|f_n| - |f_n| | <= |τ_n(g)f_n - f_n|` pointwise. So `Σ m(g)‖κ(g)|f_n| - |f_n|‖^2 <= C s_n^2`. By the spectral gap `|f_n|` has distance at most `C s_n` from the constant `∫|f_n|`, and since `|f_n|` is a unit vector, `‖|f_n| - 1‖ <= C s_n`.

*The phase.* Let `u_n = f_n/|f_n|`, and `u_n = 1` where `f_n = 0`. Then `‖u_n - f_n‖ = ‖1 - |f_n|‖ <= C s_n`. As `|τ_n(g)u_n| = 1`,

`‖κ(g)u_n - u_n‖ <= ‖exp(-i s_n x(b(g))) - 1‖ + ‖τ_n(g)u_n - u_n‖ <= s_n‖b(g)‖ + ‖τ_n(g)f_n - f_n‖ + 2C s_n`.

So `Σ m(g)‖κ(g)u_n - u_n‖^2 <= C s_n^2`, and by the spectral gap `u_n` has distance at most `C s_n` from a constant. We multiply `f_n` by a number of absolute value 1 and get `‖u_n - 1‖ <= C s_n`. Hence `f_n = 1 + s_n w_n` with `‖w_n‖ <= C`.

*The limit.* We pass to a subsequence such that `w_n` converges weakly to some `w ∈ L^2(X)`. For each `g`

`(τ_n(g)f_n - f_n)/s_n = (exp(i s_n x(b(g))) - 1)/s_n + exp(i s_n x(b(g)))κ(g)w_n - w_n`.

The first term converges to `i x(b(g))` in norm. The second converges weakly to `κ(g)w`: for `h ∈ L^2(X)` the functions `exp(-i s_n x(b(g)))h` converge to `h` in norm. As the norm is weakly lower semicontinuous, (3) and Fatou's lemma give

`Σ_g m(g)‖i x(b(g)) + κ(g)w - w‖^2 <= e_b(m) - ε`.

Project to the space of the variables `x(ξ)`, `ξ` in the complexification of `H`. It is invariant under `κ`. If the projection of `w` is `x(c' + ic)` with `c', c ∈ H`, then the imaginary part gives `Σ m(g)‖b(g) + π(g)c - c‖^2 <= e_b(m) - ε`. This contradicts the definition of `e_b(m)`. ∎

*A check.* Let `Γ` be the free group on two generators and `ψ(g) = |g|`, the word length. It is the square norm of a cocycle for a multiple of `λ`. For the uniform measure `m` on the two generators and their inverses (not a weight in our sense, but the formulas are the same) `r_m(exp(-tψ)) = (3e^{-t} + e^t)/4` for small `t`, with derivative `-1/2` at 0. And `e_b(m) = lim m^n(ψ)/n = 1/2` is the speed of the random walk. (The formula for `r_m` is Theorem 6.10 of Arano, Isono and Marrakchi.)

## 3. Proof of Theorem 1

If `π` is tempered, then so are its tensor powers. So `κ_0` for the Gaussian action of `π` is weakly contained in `λ`, and has no almost invariant vectors, as `Γ` is not amenable. So we can assume that the Gaussian action of `π` has spectral gap. Let `b` be an unbounded cocycle for `π`. We choose a weight `m` with `m(ψ) < ∞`, where `ψ = ‖b‖^2`. This is possible, since `ψ(g) = ψ(g^{-1})`.

Let `a_t` be the action `a_φ` for `φ = exp(-tψ)`. By Lemma 2, `N_m(a_t) = max(ρ(m), r_m(t))`. By Proposition 4, `r_m(t) < 1` for small `t > 0`, and by Lemma 3 `r_m` does not increase; so `r_m(t) < 1` for all `t > 0`. By Lemma 3 `r_m` is continuous on `[0,∞)`, since a finite convex function is continuous on `(0,∞)`. So `N_m(a_t)`, `t > 0`, takes all values in some interval `(1-ε, 1)`. By (1) actions with different values are not weakly equivalent. All `a_t` are free, and they are strongly ergodic since `N_m(a_t) < 1`. ∎

## 4. Proof of the corollary

1. Let `Γ` be nonamenable with nonzero first `L^2`-Betti number. Then `H^1(Γ, ℓ^2Γ) ≠ 0` (Bekka and Valette for finitely generated groups; Peterson and Thom, arXiv:0708.4327, in general). A bounded cocycle is a coboundary, so there is an unbounded cocycle for `λ`. Its real or its imaginary part is an unbounded cocycle for the real regular representation.

2. Let `F` be free on the finite set `S`, `G = F/N` and `q : F -> G`. For `x ∈ S` there is exactly one cocycle `b_x : F -> ℓ^2(G)`, for the representation `λ_G∘q` on the real space `ℓ^2(G)`, with `b_x(x) = δ_e` and `b_x(y) = 0` for `y ∈ S \ {x}`. (This is the Fox derivative.) On `N` it is a homomorphism to an abelian group. So it vanishes on `[N,N]`, and it is a cocycle of `Γ = F/[N,N]`. If `b_x` vanishes on `N` for all `x ∈ S`, then `N = [N,N]`, by the theorem of Magnus that the common kernel of the maps `b_x|N` is `[N,N]`. This is impossible, since `N ≠ 1` is free. So some `b_x` is a nonzero homomorphism on `N`, and it is unbounded. The representation `λ_G∘q` need not be tempered for `Γ`. But the Koopman representation `κ_0` of its Gaussian action is a representation of `G` that is weakly contained in `λ_G`. It has no almost invariant vectors, since `G` is not amenable. So the general form of Theorem 1 applies.
   A free subgroup of `Γ` meets the abelian normal subgroup `N/[N,N]` in an abelian normal subgroup. If the free subgroup is not abelian, this intersection is trivial, and `G` has a nonabelian free subgroup.

3. If `q : Γ -> Q` is a quotient map and `Q` has a cocycle `b` for `π` as in the general form of Theorem 1, then `b∘q` is an unbounded cocycle for `π∘q`, and the Gaussian action of `π∘q` has spectral gap. ∎

## 5. Proof of Theorem 2

Let `S` be the finite generating set of `G`. As `G` is not amenable, it has at least two elements. Let `x ≠ y` be in `S`, and let `k` be the order of `y` in `G`. We use the cocycles `b_x`, `b_y` of `Γ = F/[N,N]` from Section 4. For each `z ∈ S` of order `j` in `G` the element `z^j` lies in `N`, and `b_z(z^j)` is the sum of `δ_h` over the powers `h` of `z`. So `b_x` and `b_y` are unbounded. For real numbers `α > 0` the same holds for `αb_x`. As in Section 4, the Gaussian action of each multiple of `λ_G∘q` has spectral gap.

**Step 1.** *There are weights `m`, `m'` and a number `α > 0` with `α^2 e_{b_x}(m) > e_{b_y}(m)` and `α^2 e_{b_x}(m') < e_{b_y}(m')`.*

Let `m` be a weight for which `‖b_x‖^2` and `‖b_y‖^2` have finite mean. By Proposition 4(a) `e_{b_x}(m) > 0`, and we choose `α` with the first inequality. For `0 < δ < 1` let `m_δ = (1-δ)ν + δm`, where `ν` is the uniform measure on the images of `y` and `y^{-1}` in `Γ`. As `b_x` vanishes on these two elements, `e_{b_x}(m_δ) <= δ m(‖b_x‖^2)`. For `c ∈ ℓ^2(G)` the vectors `b_y(y) + yc - c` and `δ_e` have the same projection to the space of `y`-invariant vectors, and its square norm is `1/k`. The norm for `y^{-1}` is the same as for `y`. So `e_{b_y}(m_δ) >= (1-δ)/k`. For small `δ` the weight `m' = m_δ` satisfies the second inequality. We fix this `δ` before we choose `t` in Step 2.

**Step 2.** We replace `b_x` by `αb_x`. Then `e_{b_x}(m) > e_{b_y}(m)` and `e_{b_x}(m') < e_{b_y}(m')`. For `t > 0` and `u ∈ [0,1]` let

`φ_{t,u} = exp(-t(u‖b_x‖^2 + (1-u)‖b_y‖^2))`, and `L_t(u) = (1/t) log r_m(φ_{t,u})`.

By Lemma 3 `L_t` is a convex function of `u`. The function in the exponent is the square norm of the cocycle `√u b_x ⊕ √(1-u) b_y`, and the infimum for this cocycle is `u e_{b_x}(m) + (1-u)e_{b_y}(m)`. So Proposition 4(b) gives, for each `u`,

`L_t(u) -> L(u) = -(u e_{b_x}(m) + (1-u)e_{b_y}(m))` for `t -> 0`.

`L` is affine with negative slope. For `1/4 <= u < v <= 3/4` convexity gives

`(L_t(v) - L_t(u))/(v - u) <= (L_t(1) - L_t(3/4))/(1/4)`,

and the right side converges to the slope of `L`. So for all small `t` the function `u -> r_m(φ_{t,u})` is strictly decreasing on `[1/4, 3/4]`. In the same way, with `L_t(1/4) - L_t(0)` as a lower bound, `u -> r_{m'}(φ_{t,u})` is strictly increasing on `[1/4, 3/4]` for all small `t`. We fix `t` so small that both hold and that both functions are larger than `ρ(m)` and `ρ(m')` on this interval. This is possible by Lemma 3. Both are less than 1, by Proposition 4 and Lemma 3.

Let `a_u` be the action `a_φ` for `φ = φ_{t,u}`. Suppose `a_u ≼ a_v` with `u, v ∈ [1/4, 3/4]`. By (1) and Lemma 2, `r_m(φ_{t,u}) <= r_m(φ_{t,v})`, so `u >= v`. In the same way `r_{m'}(φ_{t,u}) <= r_{m'}(φ_{t,v})`, so `u <= v`. Hence `u = v`, and the free, strongly ergodic actions `a_u`, `1/4 <= u <= 3/4`, form an antichain. ∎

## 6. Proof of Theorem 3

For an infinite index subgroup `H` let `s_{Γ/H}` be the shift of `Γ` on `[0,1]^{Γ/H}`. For `P ⊂ {1, 2, ...}` let `b_P` be the product of `s_Γ` and all `s_{Γ/H_j}`, `j ∈ P`. It is free. It is the shift on `[0,1]^I`, where `I` is the disjoint union of `Γ` and the sets `Γ/H_j`, `j ∈ P`. All orbits of `Γ` in `I` are infinite, so `b_P` is ergodic. If `P` does not contain all numbers, it is strongly ergodic: otherwise there is a `Γ`-invariant mean on `I` (Kechris and Tsankov, Proc. Amer. Math. Soc. 136 (2008), 687-697; the argument is repeated below), and for `n ∉ P` it is `H_n`-invariant, which is excluded as below. (The hypothesis implies that the index of each `H_j` is infinite, since a finite set `Γ/H_j` has an `H_n`-invariant mean.)

*Suppose `b_P ≼ b_Q` and `n ∈ P \ Q`.* The representation `κ_0` of `b_P` has a nonzero `H_n`-invariant vector, a function of the coordinate at the point `H_n` of `Γ/H_n`. By weak containment `κ_0` of `b_Q`, restricted to `H_n`, has almost invariant unit vectors. This representation is the sum of the tensor products of `L^2_0([0,1])` over the finite nonempty sets `E ⊂ I`. The square norms of the components of a unit vector give a probability measure on the set of these `E`. So there is an `H_n`-invariant mean on the finite nonempty subsets of `I`, and, if we replace `E` by the uniform measure on `E`, on `I`. It gives an `H_n`-invariant mean on `Γ` or, after restriction and normalization, on the union of the `Γ/H_j`, `j ∈ Q`. The second is excluded by the hypothesis. The first implies that `H_n` is amenable, and then `H_n` has an invariant mean on every nonempty `H_n`-set, which is excluded by the hypothesis too. So `b_P ≼ b_Q` implies `P ⊂ Q`. The sets `P` that contain exactly one element of each pair `{2k-1, 2k}` are continuum many, and none of them contains another one. ∎

*Direct sums.* Let `Γ` be the direct sum of nonamenable groups `G_1, G_2, ...`, and `H_n = G_n`. For `j ≠ n` the action of `G_n` on `Γ/G_j` is free. A nonamenable group has no invariant mean on a set on which it acts freely.

*Malnormal free subgroups.* Let `a`, `b` be two elements of a basis of `Λ`, and `H_n = <ab^na, a^2b^na^2>` for `n >= 1`. In a reduced word in the two generators and their inverses the letters `a` between two neighbouring powers of `b` never cancel completely: the exponents that occur are `±1`, `2`, `3`, `4` and their negatives. The same holds for the end and the beginning of a cyclically reduced word. So `H_n` is free on the two generators, and each of its elements `≠ 1` is conjugate in `Λ` to a cyclically reduced word in which all powers of `b` have exponent `n` or `-n`, and at least one occurs. Hence `H_n ∩ gH_jg^{-1} = 1` for `n ≠ j` and `g ∈ Λ`. For `g ∈ Γ \ Λ` this holds since `Λ` is malnormal. So `H_n` acts freely on `Γ/H_j`, and we conclude as before.

*Acylindrically hyperbolic groups.* By Osin (arXiv:1304.1246, Theorem 1.2) such a group has a proper infinite hyperbolically embedded subgroup. By Dahmani, Guirardel and Osin (arXiv:1111.7048, Theorem 2.24(c) and Proposition 2.10) it therefore has a finite normal subgroup `K` and a hyperbolically embedded subgroup `Λ_0 = Λ × K` with `Λ` free of rank 2, and `Λ_0 ∩ gΛ_0g^{-1}` is finite for `g ∈ Γ \ Λ_0`. We take `H_n ⊂ Λ` as before. For `g ∈ Γ \ Λ_0` the group `H_n ∩ gH_jg^{-1}` is finite and torsion-free, so it is trivial. For `g = fk` with `f ∈ Λ`, `k ∈ K` it is `H_n ∩ fH_jf^{-1} = 1`.

*Quotients.* Take the preimages of the subgroups. ∎

## 7. Does this follow in a few lines from known theorems?

- Theorem 1: yes, from the theorems of Arano, Isono and Marrakchi quoted in Section 2, together with Lemma 2 and (1). For groups with a nonabelian free subgroup it is Theorem 12.3 of Bowen and Tucker-Drob (arXiv:1705.03528), whose method, the comparison of Koopman representations of Gaussian actions, is used here.
- Theorem 2: it needs the upper bound in Proposition 4(b), for which we know no source. The formula `m^n(ψ)/n -> e_b(m)` is known (Erschler and Ozawa, arXiv:1609.08585).
- Theorem 3: the proof is short. The method is that of Elek and Królicki (arXiv:1608.05332, Theorem 4), who treat the free product of five groups of order 2, together with the criterion of Kechris and Tsankov. The general statement is what is added.

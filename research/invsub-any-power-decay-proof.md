---
rg: 2
id: invsub-any-power-decay-proof
kind: route
title: In the coupled-block construction the joining parameter can be chosen after the size of the next block, which makes all powers small at once
target: invsub-transitive-with-any-power-decay
requires: []
---

The construction is that of Claude (Anthropic), <https://hexagonmath.org/2612.00240>, with simplifications from
Badea, arXiv:2612.11974, and Tao, arXiv:2612.21477. Everything needed is proved here.

**Conventions.** Hilbert spaces are complex. For operators `a, b` of norm at most 1 and `j >= 1`,
`||a^j - b^j|| <= j ||a - b||` (telescoping sum).

## 0. Blocks

A *block* `(K,t)` of dimension `d >= 1` is a Hilbert space `K` of dimension `d` with a nilpotent operator `t`, `||t|| < 1`,
that has a cyclic vector `e`. Then `e, te, ..., t^(d-1)e` is a basis, `t^d = 0`, and
`ran t^k = ker t^(d-k) = span(t^k e, ..., t^(d-1) e)` for `0 <= k <= d`.

If `0 ≠ v ∈ K`, let `k` be the *order* of `v`: `v ∈ ran t^k`, `v ∉ ran t^(k+1)`. Then `v = t^k g(t) e` with `g(0) ≠ 0`, and
`g(t)` is invertible in `C[t]`. Hence

(1) `t^2 C[t] v = ran t^(k+2)`, where `ran t^m = 0` for `m >= d`.

Let `I(t) = t^2 C[t]` and `I_1(t) = {A ∈ I(t) : ||A|| <= 1}`. Each `A ∈ I(t)` is `Σ_{2<=j<d} p_j t^j` for unique `p_j`. Put
`L(t) = max(1, sup{ Σ j|p_j| : A ∈ I_1(t) })`. It is finite because `I(t)` has finite dimension.

For `D >= 2` the space `K^D` has slots `0, ..., D-1`. Write `v_j` for the component of `v` in slot `j`, and `[b]_j` for the
vector with `b` in slot `j` and 0 elsewhere. Put `ι b = ([b]_0 + [b]_(D-1))/√2`, `V_- v = √2 v_0`, `V_+ v = √2 v_(D-1)`.
Then `ι` is an isometry and `V_± ι = 1`.

## 1. One step

**Proposition.** Let `(K,t)` be a block of dimension `d`, `L = L(t)` and `0 < τ <= (1-||t||)/2`. Let `x` act as `t` in every slot.
There are `D >= 2d+1` and operators `y` and `R ≠ 0` on `K^D`, depending only on `(K,t)` and `τ`, such that for
**every** `ε` with `0 < ε <= τ/||R||` the operator `S = x + εR` has these properties.

- (a) `(K^D, S)` is a block of dimension `dD`, and `||S - x|| <= τ`.
- (b) `||S^k|| <= ε` for all `k >= d`.
- (c) There is `μ > 0` such that for all `v, w ∈ K^D` with `||v||, ||w|| <= 2`, `||V_- v|| >= 1/2` and `||V_+ w|| >= 1/2` there is
  `A ∈ I_1(S)` with `Re<Av,w> >= μ`.
- (d) For all `A_-, A_+ ∈ I_1(t)` there is `G ∈ I_1(S)` with `||G - (A_- ⊕ 0 ⊕ ... ⊕ 0 ⊕ A_+)|| <= 10 L τ`.

The number `μ` may depend on `ε`. The bounds in (a) and (d) do not.

*Multipliers.* There are `D >= 2d+1` and complex `u_0 = -1`, `u_(D-1) = 1`, `|u_j| <= τ` for `0 < j < D-1`, with
`Π_j (1 - u_j z) ≡ 1 mod z^d`. For `d <= 2` take `u_j = 0` inside. Let `d >= 3`. For an integer `m >= 1` let `P` be the
Taylor polynomial of `(1-z^2)^(-1/m)` at 0 of degree at most `d-1`. Then `P = 1 + Σ_{1<=i<=(d-1)/2} α_i z^(2i)` with
`α_i = (1/m)(1/m+1)...(1/m+i-1)/i!`, so `0 < α_i <= 1/m`. If `m > Σ_i τ^(-2i)`, then `|P(z) - 1| < 1` for `|z| <= 1/τ`. So all
zeros of `P` have modulus greater than `1/τ`, and `P(z) = Π(1 - wz)` over the reciprocals `w` of the zeros, `|w| < τ`. Since
`(1-z^2) P(z)^m ≡ 1 mod z^d`, we can take each `w` with `m` times its multiplicity as inner multipliers. Add zeros until
`D >= 2d+1`.

*The operator `y`.* Put `(yv)_j = u_j t v_j + τ v_(j-1)`, `v_(-1) = 0`. It commutes with `x`. Over the commutative ring `C[t]` it is
a lower triangular `D × D` matrix with diagonal entries `u_j t`. By Cayley-Hamilton `Π_j (y - u_j x) = 0`. If
`Π_j(1 - u_j z) = Σ c_m z^m`, this product is `Σ_m c_m x^m y^(D-m)`. Here `c_0 = 1`, `c_m = 0` for `1 <= m < d`, and `x^m = 0` for
`m >= d`. So `y^D = 0`. Also `||y|| <= ||t|| + τ < 1`.

*A basis.* Put `g_ij = x^i y^j [e]_0` for `0 <= i < d`, `0 <= j < D`. The vector `g_ij` vanishes in the slots after `j`, and its
component in slot `j` is `τ^j t^i e`. So the `g_ij` form a basis of `K^D`. With `g_dj = g_iD = 0` we have
`x g_ij = g_(i+1,j)` and `y g_ij = g_(i,j+1)`.

*The operator `R`.* Let `R g_(d-1,j) = g_(0,j+1)` and `R g_ij = 0` for `i < d-1`. Then `R ≠ 0`. Neither `y` nor `R` depends on `ε`.
For `S = x + εR` we have `S g_ij = g_(i+1,j)` if `i < d-1`, and `S g_(d-1,j) = ε g_(0,j+1)`. Therefore

(2) `S^(i+dj) g_00 = ε^j g_ij`, `S^(dD) = 0`, `S^d = ε y`.

*(a)* By (2) `S` is nilpotent with cyclic vector `g_00`. Further `||S - x|| = ε||R|| <= τ` and `||S|| <= ||t|| + τ < 1`.

*(b)* For `k >= d`, `||S^k|| <= ||S||^(k-d) ||εy|| <= ε`.

*(c)* By (2) `ran S^m` is the span of the `g_ij` with `i + dj >= m`.
- Let `v_0 ≠ 0`. The component of `g_ij` in slot 0 is `t^i(-t)^j e`, which is 0 if `i + j >= d`. If `i + j <= d-1`, then
  `i + dj <= d(i+j) <= d(d-1)`. So all vectors in `ran S^(d(d-1)+1)` vanish in slot 0. Hence `v` has order `k <= d(d-1)`
  with respect to `S`.
- For `b ∈ K` we have `y[b]_(D-1) = [tb]_(D-1)`, because `u_(D-1) = 1`. So `S^(d^2)[b]_(D-1) = ε^d [t^d b]_(D-1) = 0`, and
  `[b]_(D-1) ∈ ker S^(d^2) = ran S^(d(D-d))`.
- Since `D >= 2d+1`, `d(D-d) >= d^2 + d >= d(d-1) + 2`. By (1) for `S`, `I(S)v = ran S^(k+2) ⊇ ran S^(d(D-d))`, which contains every
  `[b]_(D-1)`.

So if `v_0 ≠ 0` and `w_(D-1) ≠ 0`, some `A ∈ I(S)` has `Av = [w_(D-1)]_(D-1)` and `<Av,w> = ||w_(D-1)||^2 > 0`. Therefore
`F(v,w) = max{Re<Av,w> : A ∈ I_1(S)}` is positive on the compact set of pairs in (c). `F` is continuous, because `I_1(S)` is
compact. Let `μ` be its minimum on that set.

*(d)* Let `A_- = Σ p_j t^j` and `A_+ = Σ q_j t^j`, `2 <= j < d`. For commuting `X, Y` put
`Φ(X,Y) = (1/2) Σ_j X^(j-2) [ p_j (Y^2 - XY) + q_j (Y^2 + XY) ]`.
- Let `y'` act as `-t` in slot 0, as `t` in slot `D-1` and as 0 elsewhere. Then `Φ(x,y') = A_- ⊕ 0 ⊕ ... ⊕ 0 ⊕ A_+ =: E`.
- `||y - y'|| <= 2τ`, so `||y^2 - y'^2|| <= 4τ` and `||xy - xy'|| <= 2τ`. As `Σ|p_j| <= L/2` and `Σ|q_j| <= L/2`,
  `||Φ(x,y) - E|| <= 3τ(Σ|p_j| + Σ|q_j|) <= 3Lτ`.
- `y = S^d/ε` commutes with `S`, and `||S - x|| <= τ`. Replacing `x` by `S` changes `x^(j-2)y^2` by at most `(j-2)τ` and `x^(j-1)y`
  by at most `(j-1)τ`. So `||Φ(S,y) - Φ(x,y)|| <= τ(Σ j|p_j| + Σ j|q_j|) <= 2Lτ`.
- `y^2 = S^(2d)/ε^2` and `Sy = S^(d+1)/ε` are multiples of `S^2`, so `Φ(S,y) ∈ I(S)`. As `||E|| <= 1`, `||Φ(S,y)|| <= 1 + 5Lτ`.
  Then `G = Φ(S,y)/(1+5Lτ)` lies in `I_1(S)` and `||G - E|| <= 5Lτ + 5Lτ`. The factor `1/ε` in
  `y = S^d/ε` does no harm: `y` was fixed before `ε`, and `ε` enters the estimates only through `||S|| <= 1` and `||S - x|| <= τ`. ∎

## 2. The operator

Let `K_0 = C`, `t_0 = 0`, `d_0 = 1`. Suppose blocks `(K_i,t_i)` of dimension `d_i` for `i <= n` and numbers `τ_i, μ_i` for
`1 <= i <= n` are chosen. Let `L_n = L(t_n)`. Choose `τ_(n+1) > 0` so small that

- `τ_(n+1) <= (1-||t_n||)/2`, and `τ_(n+1) <= τ_n/2` if `n >= 1`;
- `Γ_(n+1) := 10 L_n τ_(n+1)` satisfies `Γ_(n+1) <= 2^(-n-1) μ_i/4` for `1 <= i <= n`;
- `4k τ_(n+1) <= a_k` for `1 <= k < d_n`.

The Proposition for `(K_n,t_n)` and `τ_(n+1)` gives `D_(n+1)`, `y`, `R`. Let `d_(n+1) = d_n D_(n+1)`. **Only now** choose
`ε_(n+1) > 0` with `ε_(n+1) <= τ_(n+1)/||R||` and

(3) `ε_(n+1) <= a_k/2` for all `k` with `d_n <= k < d_(n+1)`.

Let `K_(n+1) = K_n^(D_(n+1))`, `t_(n+1) = S`, and let `μ_(n+1)` be the number from (c).

Identify `K_n` with `ι K_n ⊆ K_(n+1)`, and let `H` be the completion of the union of the `K_n`. It is separable, and it has
infinite dimension because `d_(n+1) >= 3d_n`. So `H ≅ l^2`. Let `P_n` be the projection onto `K_n`.

For `A ∈ B(K_n)` let `A⊗1` act as `A` in every slot of `K_(n+1)`. Then `(A⊗1)ι = ιA`. Iterating, we get an operator `Â` on `H`. The map
`A ↦ Â` is a unital isometric *-homomorphism, `Â` is reduced by `K_m` for all `m >= n`, `Â|K_n = A`, and `(A⊗1)^ = Â`. By (a)
`||t̂_(n+1) - t̂_n|| <= τ_(n+1)`. So `T = lim t̂_n` exists in norm, `||T|| <= 1`, and

(4) `||T - t̂_n|| <= Σ_{i>n} τ_i <= 2τ_(n+1)`.

**Decay.** Let `k >= 1` and let `n >= 1` be such that `d_(n-1) <= k < d_n`. By (b) and (3) `||t_n^k|| <= ε_n <= a_k/2`. By (4)
`||T^k - t̂_n^k|| <= 2k τ_(n+1) <= a_k/2`. So `||T^k|| <= a_k`.

## 3. No invariant subspaces

Suppose `M` is a closed invariant subspace, `M ≠ 0, H`. Take unit vectors `ξ ∈ M`, `ζ ⊥ M`. Then `<q(T)ξ,ζ> = 0` for every
polynomial `q`. Fix `n >= 1` such that `ξ' = P_(n-1)ξ` and `ζ' = P_(n-1)ζ` satisfy `||ξ-ξ'||, ||ζ-ζ'|| <= 1/8`. Let `N >= n`, `v = P_N ξ`,
`w = P_N ζ`. Then `||v-ξ'||, ||w-ζ'|| <= 1/8` and `||ξ'||, ||ζ'|| >= 7/8`.

*Copies of `K_n`.* For a sign string `s = (s_(n+1), ..., s_N)` let `j_s : K_n → K_N` be the composition of the maps that put a
vector in slot 0 (sign `-`) or in the last slot (sign `+`). The `j_s` are isometries with orthogonal ranges, and the
inclusion `K_n ⊆ K_N` is `2^(-(N-n)/2) Σ_s j_s`. Put `W_s = 2^((N-n)/2) j_s^*`. Then `W_s u = u` for `u ∈ K_n`, and the average of
`||W_s z||^2` over all `s` is at most `||z||^2` for `z ∈ K_N`.

*Good strings.* The average of `||W_s v - ξ'||^2 = ||W_s(v-ξ')||^2` is at most `1/64`. So `||W_s v - ξ'|| >= 1/4` for at most a quarter of
the strings. The same holds for `w, ζ'`. So for at least half of the strings, called good, `||W_s v - ξ'|| < 1/4` and
`||W_s w - ζ'|| < 1/4`. For good `s` both `W_s v` and `W_s w` have norm at most 2. Since `ξ' ∈ K_(n-1)`, `V_- ξ' = ξ'`, so
`||V_- W_s v|| >= 7/8 - √2/4 > 1/2`. Likewise `||V_+ W_s w|| > 1/2`. By (c) for `t_n` there is `A_s ∈ I_1(t_n)` with
`Re<A_s W_s v, W_s w> >= μ_n`. For the other `s` put `A_s = 0`. Let `C = Σ_s j_s A_s j_s^*`. Then

(5) `Re<Cv,w> = 2^(-(N-n)) Σ_s Re<A_s W_s v, W_s w> >= μ_n/2`.

*Merging.* For every family `A_s ∈ I_1(t_n)` there is `A ∈ I_1(t_N)` with `||A - Σ_s j_s A_s j_s^*|| <= Σ_{n<m<=N} Γ_m`. This is trivial
for `N = n`. For the step to `N+1`, let `C_±` be the operators on `K_N` built from the strings with last sign `±`, and let
`B_± ∈ I_1(t_N)` approximate them. The operator to approximate is `C_- ⊕ 0 ⊕ ... ⊕ 0 ⊕ C_+`. It differs from
`B_- ⊕ 0 ⊕ ... ⊕ 0 ⊕ B_+` by at most `Σ_{n<m<=N} Γ_m`, since the norm of a direct sum is the maximum. By (d) the latter is within
`10 L_N τ_(N+1) = Γ_(N+1)` of some `A ∈ I_1(t_(N+1))`.

*Conclusion.* Take `A ∈ I_1(t_N)` for the family above, `A = p(t_N)` with `p = Σ p_j z^j ∈ z^2 C[z]` and `Σ j|p_j| <= L_N`. Then
`Â = p(t̂_N)`, and by (4) `||p(T) - Â|| <= L_N · 2τ_(N+1) <= Γ_(N+1)`. Since `K_N` reduces `Â`,
`<Âξ,ζ> = <Av,w> + <Â(ξ-v), ζ-w>`. As `Σ_{m>n} Γ_m <= μ_n/4`,

`Re<p(T)ξ,ζ> >= μ_n/2 - Σ_{n<m<=N+1} Γ_m - ||ξ-v|| ||ζ-w|| >= μ_n/4 - ||ξ - P_N ξ|| ||ζ - P_N ζ||`.

Here `n` is fixed and the last product tends to 0 as `N → ∞`. For large `N` the right side is positive, but the left side is
0. This is a contradiction. ∎

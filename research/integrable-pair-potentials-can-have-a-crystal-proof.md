---
rg: 2
id: integrable-pair-potentials-can-have-a-crystal-proof
kind: route
title: "Add one attractive scale after the other, each so long that it acts like a mean field on the ones before; convexity of the pressure then carries the order through all scales"
target: integrable-pair-potentials-can-have-a-crystal
requires: []
---

We write the proof for `d = 3`. It is the same in every dimension, with other constants.

**The idea.** Let `m_k(y)` be the density wave `e^{2πi x_j}`, averaged over a box of side `l_k` at `y`. The energy rewards `|m_k|^2` at every scale. The gain in pressure from a new scale is at least the gain a mean field would give, and the state at the scale before already shows how large that is. So the new scale is ordered at least as well as the one before, up to an error that goes to zero as its length grows. All errors together stay small.

## 1. The potential

`Q_l = [0,l)^3` with a positive integer `l`. For a configuration `X`, finite on a torus of integer side `S` or locally finite in `R^3`, put

    ρ_l(y) = l^{-3} #(X ∩ (y+Q_l)),      m_{l,j}(y) = l^{-3} Σ_{x ∈ X ∩ (y+Q_l)} e^{2πi x_j},   j = 1,2,3.

Let `l_0 | l_1 | l_2 | ...` be integers; we write `ρ_n`, `m_n` for the scale `l_n`. The weights are `w_n = w_1 θ^{n-1}`, with `W = Σ w_n` and `T_n = Σ_{k>n} w_k`. The energy on the torus `Λ` with the scales `1, ..., n` is

    H_n(X) = (1/2) ∫_Λ [ A ρ_0(y)^2 - Σ_{k≤n} w_k |m_k(y)|^2 ] dy,      |m_k|^2 = Σ_j |m_{k,j}|^2.

With `τ_l(x) = Π_i l^{-2} max(l-|x_i|, 0)` this is half the sum over all pairs `(x,x')`, also `x = x'`, of `φ_n(x-x')`, where `φ_n` has the scales up to `n` of

    φ = A τ_{l_0} - Σ_k w_k τ_{l_k}(x) Σ_j cos(2π x_j).

The terms with `x = x'` give a constant per particle, which only changes the activity. We have `0 ≤ τ_l ≤ l^{-3}`, `∫ τ_l = 1`, and `τ_l(x) = 0` for `|x| > √3 l`. So `ψ(r) = A l_0^{-3} 1{r ≤ √3 l_0} + 3 Σ_k w_k l_k^{-3} 1{r ≤ √3 l_k}` is an integrable envelope.

**(1)** `|m_{k,j}| ≤ ρ_k`, and `∫ ρ_k^2 ≤ ∫ ρ_0^2`, since `y+Q_{l_k}` is a disjoint union of translates of `Q_{l_0}`, so that `ρ_k` is a mean of translates of `ρ_0`. Hence `H_n ≥ (1/2)(A-3W) ∫ ρ_0^2`.

*Superstability.* Let `X` be finite in `R^3` and `n_c` the number of its particles in the unit cell `c`. The cell lies in `y+Q_{l_0}` for a set of `y` of volume `(l_0-1)^3`, and the sum of `n_c^2` over the cells in `y+Q_{l_0}` is at most `(l_0^3 ρ_0(y))^2`. So by (1), with all scales, `Σ_{x,x'} φ(x-x') ≥ (A-3W) l_0^{-6} (l_0-1)^3 Σ_c n_c^2`, and `A > 3W`, `l_0 ≥ 2`.

The reference measure is `dX = Σ_N z^N/N! dx_1...dx_N` with `z = e^A`, fixed, also when `A` is varied in `H`. For `h ∈ R^3` let

    Ξ_{S,n}(h) = ∫ exp( -H_n(X) + Σ_{x∈X} Σ_j h_j cos 2πx_j ) dX,      P_{S,n}(h) = S^{-3} log Ξ_{S,n}(h).

An upper index `A'` means that `A` is replaced by `A'` in `H`.

**Constants.** `η = 10^{-4}`, `θ = η/12`, `w_1 = 10^7`, `A = 3W/η^2`, and `l_0` with `ε_0 := (1/2) A l_0^{-3} ≤ η`. The other `l_n` are chosen one after the other in section 4.

## 2. The limit of the pressure

For a cube `b` of integer side `L` let `Ξ_{b,n}(h)` be the same integral over configurations in `b`, in free space.

**Lemma 1.** For `A' > 3W`, along `S = m!`, the limit `P_n^{A'}(h)` exists. It equals the supremum over `L` and the position of `b` of `(L+l_n)^{-3} log Ξ^{A'}_{b,n}(h)`, and it is finite and convex, so continuous, in `(A',h)`. It depends on the `|h_j|` only, also for fields `Re( conj(h_j) e^{2πi x_j} )` with complex `h_j`.

*Proof.* Lower bound: put translates of `b` with gaps `l_n` into the torus and allow particles only there. No cube `y+Q_{l_k}` meets two of them, so the energies add up; the shifts are integer vectors, so the field is the same in each. Upper bound: if `L` divides `S`, the splitting (4) below, with the mean over integer positions of the grid, gives `Ξ_S^{A'} ≤ max (Ξ_b^{A'-2κ})^{(S/L)^3}` over the positions, with `κ → 0` for `L → ∞`, since the fraction of bad positions is at most `3(l_k+1)/L`. So `limsup P_S^{A'}` is at most the limit for `κ → 0` of the supremum for `A'-2κ`. The supremum is convex in `(A',h)` as a supremum of convex functions, and finite by (2). So it is continuous, and both bounds agree. A shift of `X` changes the phases of `h`. ∎

**(2) Upper bound.** For `b ≥ 0` and `Â = A'-3W` we have `(1/2) Â ρ_0^2 ≥ Â b ρ_0 - (1/2) Â b^2`, so

    P^{A'}_{S,n}(h) ≤ z e^{-Âb} Π_j I_0(h_j) + (1/2) Â b^2,

where `I_0` is the modified Bessel function. For `b = |h|_1/Â` this is at most `z + |h|_1^2/(2Â)`. For `h = 0`, activity `e^{A-t}` and `b = (A-t)/Â` it is at most `1 + (A-t)^2/(2Â)`. For `n = 0` there is no `3W`, so `P_{S,0}(0) ≤ 1 + A/2`.

**(3) Lower bound.** `P_{S,0}(h) ≥ 1 + A/2 - ε_0 + Σ_j log I_0(h_j)`. This is the Gibbs variational principle with the Poisson process of intensity `Π_j e^{h_j cos 2πx_j}/I_0(h_j)`. Its mean over unit cells is 1 and `l_0` is an integer, so `E ρ_0(y)^2 = 1 + l_0^{-3}`.

## 3. One scale more

Let `F_n(h) = sup_{a ∈ R^3} [ P_{n-1}(h + w_n a) - (1/2) w_n |a|^2 ]`. By (2), `P_{n-1}(w_n a) ≤ z + 3 w_n^2 |a|^2/(2(A-3W))`, and `A-3W > 12W`. So the supremum for `h = 0` is attained at some `a_n`. `F_n` does not depend on `l_n`.

**Lemma 2.** `P_n(h) ≥ F_n(h) ≥ F_n(0) + h·a_n`, and `F_n(0) - P_{n-1}(0) ≤ (1/2) w_n |a_n|^2`.

*Proof.* `(1/2)|m|^2 ≥ a·Re m - (1/2)|a|^2`, and `∫ Re m_{n,j}(y) dy = Σ_x cos 2πx_j`. This gives `P_{S,n}(h) ≥ P_{S,n-1}(h+w_n a) - (1/2) w_n |a|^2`. The convex function `P_{n-1}` is touched from above at `w_n a_n` by the smooth function `const + |·|^2/(2w_n)`, so it is differentiable there with gradient `a_n`. So `P_{n-1}(h+w_n a_n) ≥ P_{n-1}(w_n a_n) + h·a_n`, and `P_{n-1}(w_n a_n) - P_{n-1}(0) ≤ w_n |a_n|^2`. ∎

**Lemma 3.** Let the scales up to `n-1` be fixed. Then `ε_n := max(0, P_n(0) - F_n(0))` tends to 0 for `l_n → ∞`.

*Proof.* Let `L = l_n`, `w = w_n`, and `S` a multiple of `L`. For `s ∈ [0,L)^3` let the boxes `b` be those of the grid `s + L Z^3`, `X_b = X ∩ b` and `m_b = L^{-3} Σ_{x∈X_b} e^{2πi x_j}`. Then `∫ |m_n(y)|^2 dy = L^3 mean_s Σ_b |m_b|^2`.

Splitting `H_{n-1}` into boxes leaves the cross terms. Those with `A` are `≥ 0`. For a scale `k < n` they are at least `-(3/2) w_k ∫_{G_k(s)} ρ_k^2`, where `G_k(s)` is the set of `y` for which `y+Q_{l_k}` meets two boxes. A given `y` lies in `G_k(s)` for at most the fraction `3 l_k/L` of all `s`. So by (1) the mean over `s` of all cross terms is at least `-κ ∫ ρ_0^2` with `κ = (9/2) W l_{n-1}/L`, and `κ = 0` for `n = 1`. We apply this to `H_{n-1}^{A-2κ} = H_{n-1}^A - κ ∫ ρ_0^2` and get

**(4)** `H_n^A(X) ≥ mean_s Σ_b [ H_{n-1}^{A-2κ}(X_b) - (1/2) w L^3 |m_b|^2 ]`.

By Jensen `exp(-H_n)` is at most the mean over `s` of the products. So `Ξ_{S,n}(0) ≤ (Ξ_b^*)^{(S/L)^3}` with `Ξ_b^* = ∫_b exp( -H_{n-1}^{A-2κ} + (1/2) w L^3 |m_b|^2 ) dX`. For a mesh `g > 0` each `m ∈ C^3 = R^6` has a point `a ∈ g Z^6` with `|m-a|^2 ≤ 3g^2/2`, and `(1/2)|m|^2 = Re(conj(a)·m) - (1/2)|a|^2 + (1/2)|m-a|^2`. So with Lemma 1

    Ξ_b^* ≤ e^{(3/4) w L^3 g^2} Σ_a exp( (L+l_{n-1})^3 P_{n-1}^{A-2κ}(wa) - (1/2) w L^3 |a|^2 ).

By (2) the exponent is at most `L^3 (2z - w|a|^2/4)` for large `L`. So points `a` far away do not matter, and for the finitely many others `P_{n-1}^{A-2κ}(wa) → P_{n-1}(wa)`. So `limsup_L P_n(0) ≤ (3/4) w g^2 + F_n(0)`. Now let `g → 0`. ∎

## 4. The order survives all scales

`P_0(0) ≤ 1 + A/2`, and (3) with `a = (1,1,1)` gives `F_1(0) - P_0(0) ≥ 3( log I_0(w_1) - w_1/2 ) - ε_0`. As `I_0(w) ≥ e^{w-1/2}/(π√w)`, Lemma 2 gives `|a_1|^2 ≥ 3 - 2η`.

For `n ≥ 2` we use Lemma 2 for `n-1` with `h = w_n a_{n-1}` and the definition of `ε_{n-1}`:

    F_n(0) - P_{n-1}(0) ≥ P_{n-1}(w_n a_{n-1}) - P_{n-1}(0) - (1/2) w_n |a_{n-1}|^2
                        ≥ F_{n-1}(h) - F_{n-1}(0) - ε_{n-1} - (1/2) w_n |a_{n-1}|^2
                        ≥ (1/2) w_n |a_{n-1}|^2 - ε_{n-1}.

With Lemma 2 for `n` this gives `|a_n|^2 ≥ |a_{n-1}|^2 - 2ε_{n-1}/w_n`. The weights are fixed already. So by Lemma 3 we can choose `l_{n-1}` so large that `ε_{n-1} ≤ η 2^{-n} w_n/2`, and also `l_{n-1} ≥ 1/w_{n-1}`, which is used only for the remarks on the known theorems. Then for all `n`

**(5)** `|a_n|^2 ≥ 3 - 3η` and `(2/w_n)( F_n(0) - P_{n-1}(0) ) ≥ 3 - 4η`.

For `n = 1` the second one was shown above.

## 5. The state

Let `S = m!`, let `n_S → ∞` so slowly that `S ≥ 2 l_{n_S}`, and let `μ_S` be the Gibbs state on the torus with energy `H_{n_S}`, activity `z` and `h = 0`. It is translation invariant.

**Density.** `S^{-3} log Ξ` is convex in `A`, in `log z` and in `w_n`. With step `δ = ηA`, by (2) and (3),

    E_S ρ_0^2 ≤ (2/δ)( P_S^{A-δ} - P_S^A ) ≤ (2/δ)( A^2/(2(A-δ-3W)) - A/2 + ε_0 ) ≤ 1 + 4η.

With step `t = ηA` in `log z`: `E_S ρ_0 ≥ (1/t)( A/2 - ε_0 - (A-t)^2/(2(A-3W)) ) ≥ 1 - 3η`. In the same way `E ρ_0^2 ≤ 2` for all `A' ∈ [A-3W, A]`, with any set of the scales.

**Order.** Leave out scale `n`. By convexity in `w_n`, `E_S |m_n(0)|^2 ≥ (2/w_n)( P_S(all) - P_S(all but n) )`. Here `P_S(all) ≥ P_{S,n}(0)`. The scales above `n` contribute at most `(3/2) T_n ∫ ρ_0^2` to the exponent, so `P_S(all but n) ≤ P_{S,n-1}^{A-3T_n}(0) ≤ P_{S,n-1}(0) + 3T_n`. As `T_n ≤ η w_n/6`, (5) gives `liminf_S E_S |m_n(0)|^2 ≥ 3 - 5η` for each `n`. Since `(ρ_n - |m_{n,j}|)^2 ≤ ρ_n^2 - |m_{n,j}|^2` and `E_S ρ_n^2 ≤ E_S ρ_0^2`, we get `limsup E_S (ρ_n - |m_{n,j}|)^2 ≤ 17η`, and so

**(6)** `liminf_S E_S |m_{n,j}(0)| ≥ 1 - 3η - √(17η) > 0.95` for all `n` and `j`.

**Limit.** Let `ν` be the Poisson process of intensity `z`. The relative entropy of `μ_S` to `ν` is at most `z S^3`, since `H ≥ 0` and `Ξ ≥ 1`. By superadditivity and translation invariance it is at most `z|B|` in each cube `B` whose side divides `S`. So a subsequence converges, on each cube, against all bounded measurable functions of the configuration in the cube, to a translation-invariant `μ`, and `μ` is locally absolutely continuous to `ν`. By `E_S ρ_0^2 ≤ 2` the numbers of particles in cubes are uniformly integrable, so (6) holds for `μ`, and `E_μ ρ_0^2 ≤ 1 + 4η`.

**`μ` is a Gibbs state for `φ`.** Let `D` be a bounded set. On the torus, the configuration in `D`, given the one outside, has a density proportional to `exp(-U_S(Y | X outside))` with respect to `dY`. All particles farther than `R` from `D` change the energy of one particle in `D` by at most `Σ ψ`, whose mean is at most `C ∫_{|x|>R-C} ψ`, uniformly in `S`; for the others `φ_S → φ` uniformly. The empty configuration has weight 1, and `U ≥ -|Y| u(X)` with `u(X)` tight. So the conditional means of a bounded local function converge in probability, uniformly in `S`, to functions of `X` in a ball, and the DLR equation passes to the limit. The activity is `e^{A - φ(0)/2}`.

**The symmetry is broken.** The variable `ξ_j(v) = Σ_{x ∈ X ∩ (v+[0,1)^3)} e^{2πi x_j}`, `v ∈ Z^3`, is stationary with a finite second moment. So `m_{n,j}(0) → M_j` in `L^2(μ)`, the conditional mean of `ξ_j(0)` given the `Z^3`-invariant events. A shift of `X` by `v ∈ R^3` multiplies `M_j` by `e^{2πi v_j}`. A change of `X` in a bounded set does not change `M_j`, so `M_j` is measurable with respect to the outside of each bounded set.

By (6) `E|M_j| ≥ 0.95`, and `|M_j| ≤ lim ρ_n`, whose second moment is at most `1 + 4η`. So `P(M_j ≠ 0) ≥ 0.95^2/(1+4η) > 2/3`, and with positive probability all three `M_j` are not 0. The law of `(M_1, M_2, M_3)` is invariant under independent rotations of the three phases. So the event `B` that all `M_j` lie in `{ r e^{it} : r > 0, 0 ≤ t < π/2 }` has positive probability.

Let `P = μ( · | B)`. It is a Gibbs state for `φ`, because `B` does not depend on what happens in a bounded set. It is `Z^3`-invariant, because the `M_j` are. Its density has the Fourier coefficients `E_P ξ_j(0) = E_P M_j ≠ 0`, since all values of `M_j` on `B` lie in one quarter of the plane. ∎

## 6. Remarks

**The line.** For `d = 1`, `φ(x) = A τ_{l_0}(x) - Σ_k w_k τ_{l_k}(x) cos(2πx)` depends only on `|x|`. For `|x| > l_0` the first term is 0 and the others have the same factor `cos 2πx`. So `∫ |x| |φ| ≥ c Σ_k w_k l_k - W l_0` with some `c > 0`, and `l_k ≥ 1/w_k` makes this infinite.

**What the potential does and does not show.** The wave vectors of the lattice are in the potential, so no lattice is selected and no rotation symmetry is broken. The particles are soft: the potential fixes the density on the scale `l_0`, and the number of particles in a unit cell fluctuates.

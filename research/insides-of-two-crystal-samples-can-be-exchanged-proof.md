---
rg: 2
id: insides-of-two-crystal-samples-can-be-exchanged-proof
kind: route
title: "Couple the two samples optimally, pass gradually from one to the other, and repeat over nested shells"
target: insides-of-two-crystal-samples-can-be-exchanged
requires: []
---

**The method isn't ours.** It follows Section 10, with Proposition 10.3, of M. Jenssen and M. Michelen, hexagonmath.org/2612.03436v1 (17 December 2026), which adapts manuscripts of Q. He; the exchange is Proposition 12.3 of hexagonmath.org/2612.01459v1 (12 December 2026). No person has checked these texts.

`C, c` are positive constants that do not depend on `r, κ, ε, T`; `b = 1/100` and `p = 40` are fixed. `|e|=1`. Sums over `e` run over bonds.

## 1. Springs

For `|z| ≤ ε κ^{1/2}` one has `|D²W_e(z) - e⊗e| ≤ C ε`, and `∇W_e(0) = 0`. **Korn:** for `v` on the torus or with finite support,

    Σ_e |D_e v|² ≤ C Σ_e (e·D_e v)².                                                              (1)

Indeed, interpolate `v` on tetrahedra and octahedra, in an octahedron with the mean value at the centre. In one cell the right side vanishes only for infinitesimal rigid motions, and these have interpolations with zero symmetric gradient. So it bounds the integral of the squared symmetric gradient, and Korn's inequality on the torus or in `ℝ³` gives (1). Applied to `ψ w` it gives, for `ψ ≥ 0`,

    Σ_e ψ_e² |D_e w|² ≤ C Σ_e ψ_e² (e·D_e w)² + C Σ_e |D_e ψ|² (|w_i|² + |w_j|²),                    (2)

`e = (i,j)`, `ψ_e` the value at either end. By (1), for small `ε_0`, the energy of the perfect sample is uniformly convex on the convex set `K = {|D_e y| < ε κ^{1/2}}`:

    D²H[v,v] ≥ c Σ_e |D_e v|².                                                                     (3)

**The perfect sample.** Under `μ` the mean of every `y_i` is 0. For `y` is the sum of a field with sum zero, whose law is invariant under translations of the labels, minus its average over `F`, plus an independent Gaussian vector with covariance `1/r`. By (3), the Brascamp-Lieb inequality and the Sobolev inequality, the average of `y` over a block of side `l` has variance at most `C/l + C/r`: the norm of `1_B/|B|` in `ℓ^{6/5}` is `|B|^{-1/6}`. In the same way `D_e y` and `y_i` have Gaussian tails with variance at most `C`. Let `Y` be `μ` conditioned on `|D_e y| < (ε/2)κ^{1/2}` and `|y_i| ≤ r^{1/2}` for all `e, i`. Since `r ≤ e^{cκε²}`, the condition has probability at least `1 - r^{-20}`. So `Φ(Y) = F* - Ent(Y|μ) ≥ F* - r^{-10}`; on the torus, `Φ` contains the term with `y_F`. For every law `ν` on `K`

    Φ(ν) = F* - Ent(ν|μ),       W²(ν, μ) ≤ C Ent(ν|μ),                                             (4)

where `W²` is the least mean value of `Σ_e |D_e(y-y')|²` over couplings. The second part is Talagrand's inequality for uniformly convex densities on a convex set.

## 2. Shells, blocks and weights

Let `J = ⌈C log r⌉` and `s_j = c r/(j+1)²`. Take nested cubical shells `Q_0 ⊂ Q_1 ⊂ ... ⊂ Q_J`, in the coordinates of a basis of `Λ` made of three bonds, in the region where the old sample satisfies the three conditions. Every site of `Q_{j-1}` is at least `s_j` layers away from both cuts of `Q_j`. For each `j` divide the region into blocks with sides between `l = r/N` and `2l`, in the same coordinates, so that the cuts of `Q_j` are faces of blocks. `Π_j` replaces a field by its block averages, repeated at each site. So `Σ_i |(Π_j x)_i|²` is a sum over sites. Each bond crosses at most one layer, and Poincaré's inequality in a block uses only bonds of the block.

Fix `j`, write `s = s_j`. At a site of depth `t` below the nearer cut let `q = max(t, s/(p log r))`, and

    φ = e^{1-s/q} for q ≤ s,   φ = 1 for q ≥ s;      d = q²/s for q ≤ s,   d = s for q ≥ s;      u = b φ.

Then `u ≤ b`, `|D_e u| ≤ C u/d`, `u/d² ≤ C/s²`, `d ≥ c s/log² r`, and at the cuts `φ ≤ C r^{-p}`. Within a block `u` changes by a factor `1 + O(N^{-1} log^4 r) ≤ 2`: here `N = (log r)^5` is needed. We use two profiles with the same `u` and `d`:

* **exchange:** `λ = 1 - bφ` near the inner cut, `λ = 1-b` on the plateau `φ = 1`, `λ = (1-b)φ` near the outer cut;
* **return:** `λ = (1-b)φ` near both cuts, `1-b` between.

In both cases `λ(1-λ) ≥ (1-b) u` and `|D_e λ| ≤ C u/d`. Let

    ‖w‖² = Σ_(e in Q_j) u_e |D_e w|² + M Σ_(i in Q_j) u_i d_i^{-2} |w_i|².

**For `M` large, `‖(1-2λ)w‖ < ‖w‖` for `w ≠ 0`.** For `(1-2λ)² ≤ 1 - 4(1-b)u`. By the product rule the first sum changes by at most `-c Σ u²|D_e w|² + C Σ u |D_e w| (u/d)|w| + C Σ u (u/d)²|w|² ≤ C Σ u² d^{-2}|w|²`, and the second by at most `-c M Σ u² d^{-2}|w|²`. Consequently `‖λw‖ ≤ ‖w‖`.

## 3. One exchange

Let `X` and `Y` be two laws whose lists of sites agree in `Q_j` and one layer beyond. In that region let `|D_e x|, |D_e y| ≤ ε κ^{1/2} - r^{-1/4}` and `|x_i|, |y_i| ≤ 4 r^{1/2}`. Couple the parts in `Q_j` so that `A = E‖Y-X‖²` is least, and given these parts draw the rest of `X` and the rest of `Y` independently. Put `w = Y - X` and

    X' = X + λw,   Y' = Y - λw   in Q_j.

With the exchange profile the two insides are exchanged and the two exteriors stay. With the return profile insides and exteriors stay. **Then**

    Φ(X) + Φ(Y) ≤ Φ(X') + Φ(Y') + C B + r^{-10},      B = E Σ_i u_i d_i^{-2} |w_i|².                (5)

*Entropy.* First the parts in `Q_j`; all matrices are written in coordinates in which `‖·‖` is the Euclidean norm. Both laws have densities, so the optimal coupling lives on a monotone graph, and with `Z = (X+Y)/2` one has almost everywhere `DX = 1-T`, `DY = 1+T` as functions of `Z`, with `T` symmetric and `-1 < T < 1` (as the derivative of a gradient). So `DX' = 1 - RT` and `DY' = 1 + RT`, with `R = 1-2λ`, `|R| < 1`. In a Schur basis `v_i` of `RT` the eigenvalues satisfy `|z_i| = |<R* v_i, T v_i>| ≤ t_i := |T v_i|`, so with Hadamard's inequality

    |det(1 - (RT)²)| = Π |1 - z_i²| ≥ Π (1 - t_i²) = Π <v_i, (1-T²) v_i> ≥ det(1 - T²).

If two values of `Z` differ by `z`, the values of `(Y-X)/2` differ by some `g` with `|g| ≤ |z|`, and those of `X'` by `z - Rg`, with `<z, z - Rg> ≥ |z|² - |R*z||z| > 0`. So `X'` determines `Z`, and so does `Y'`. By the change of variables the sum of the two entropies in `Q_j` does not go down. For the rest: given `X'` in `Q_j`, both old parts in `Q_j` are known. With the return profile the conditional entropies of the rest are therefore unchanged. With the exchange profile the inside and the exterior of `X'` are conditionally independent, with the conditional laws they had in `Y` and in `X`; the sum of the conditional entropies grows by the two conditional informations between inside and exterior, which are `≥ 0`.

*Energy.* On a bond `e = (i,k)` in `Q_j` put `δ = D_e w` and `ζ = (D_e λ) w_k`. Then `D_e X' = (1-λ_i) D_e X + λ_i D_e Y + ζ`, and `D_e Y'` has the coefficients exchanged and `-ζ`. For `ζ = 0` the energy of the two bonds falls by at least `λ_i(1-λ_i)((e·δ)² - Cε|δ|²)`, as one sees from the second derivative along the segment. The part linear in `ζ` is the scalar product of `ζ` with a difference of two gradients, at most `C|δ||ζ|`. So `ζ` costs at most `C|δ||ζ| + C|ζ|² ≤ θ u|δ|² + C_θ u d^{-2}|w_k|²`. By (2) with `ψ² = λ(1-λ)`, extended by 0, the gain is at least `c Σ u|D_e w|² - C B'`, with `B' = Σ u d^{-2}|w|²` up to `r^{-15}` from the edge, where `ψ² ≤ C r^{-p}`. For `θ` and `ε_0` small this absorbs all terms with `|δ|²`. On a bond across a cut `D_e X'` and `D_e Y'` are `D_e X`, `D_e Y` in one order or the other, changed by opposite vectors of length at most `C r^{-p}|w|`. This costs at most `C r^{-p} r`. All other bonds are carried along. This proves (5).

*Size of the new gradients.* `|ζ| ≤ C u d^{-1}|w| ≤ C r^{-1} log^8 r · r^{1/2} ≤ r^{-1/3}/4`. So in the region of the cuts the bonds of `X'` and `Y'` are at most `r^{-1/3}` longer than the longest of `X` and `Y`, and the displacements are at most three times larger.

## 4. Only block averages count

Let `U = T + N`. Suppose `r^{-2} E Σ_i(|Π_j X|² + |Π_j Y|²) ≤ C U`. Then

    B ≤ σ A + C (j+1)^4 U,      σ = C N^{-2} log^8 r = C (log r)^{-2},                                             (6)
    A ≤ 2b W_j² + C (j+1)^4 U,                                                                     (7)

where `W_j²` is the least mean value of `Σ_(e in Q_j)|D_e(x-y)|²` over all couplings. For (6) split `w` into `Π_j w` and the rest. For the first part `u d^{-2} ≤ C/s²` and `(r/s)² = C(j+1)^4`. For the second use Poincaré's inequality in each block, where `u` is constant up to a factor 2: this gives `C l² max d^{-2} Σ u|D_e w|²`. The first bound does not depend on the coupling. So for the coupling that is best for `W_j`, (6) holds with its own cost in the place of `A`, which is at most `b W_j² + M B`. As `σ` is small, (7) follows.

By section 1, `r^{-2} E Σ|Π_j Y|² ≤ C r^{-2} r³ (N/r + 1/r) ≤ C N` for the sample `Y` defined there. This is the only place where the dimension enters the size of the error.

## 5. Repetition

Now `X` is the old sample and `Y` the perfect one. For each `j = 1, ..., J` exchange on `Q_j`; the results are `X'_j`, a perfect filling with the exterior of the old sample, and `Y'_j`, a law on the torus with the old inside. Let `A_j` be the cost. The gradients of `X'_j` are allowed, so `Φ(X'_j) ≤ log Z_id`. Also `log Z_1 = Φ(X) + E log f ≤ Φ(X)`. By (5) and (6)

    log Z_1 - log Z_id ≤ Φ(Y'_j) - F* + C(j+1)^4 U + Cσ A_j.                                       (8)

(The `r^{-10}` are absorbed in `U ≥ 1`.) Next take a new copy `Ỹ` of `Y` and use the return profile on `Q_j` for the pair `Y'_j, Ỹ`. The results are `P_j`, with the old inside, and `Ỹ'_j`, which is perfect. The cost is at most `A_j`: as `Ỹ` one may take the old `Y`, and then `Y - Y'_j = λw` with `‖λw‖ ≤ ‖w‖`. The block averages of `Y'_j` satisfy the assumption of section 4: `Π_j(λw)` is `λ_B Π_j w`, `λ_B` a value of `λ` in the block, up to an error whose square sums to at most `C l² Σ u² d^{-2}|w|²`; divided by `r²` this is at most `C N^{-2} B`. By (6), and since `(j+1)^4 ≤ N`, this changes (6) for the new pair only by a further `Cσ A_j + CU`.

Let `U*` be the largest of the `2J` numbers `Φ(Y'_j), Φ(P_j)`, and `D_j = U* - Φ(Y'_j) ≥ 0`. By the last lines of section 3 the bonds of `Ỹ'_j` stay below `(ε/2)κ^{1/2} + 2r^{-1/3} < εκ^{1/2}`, so `Ỹ'_j` is a law on `K`. By (4), (5) and (6)

    Ent(Ỹ'_j | μ) = F* - Φ(Ỹ'_j) ≤ F* - Φ(Ỹ) + Φ(P_j) - Φ(Y'_j) + CB + r^{-10} ≤ D_j + C(j+1)^4 U + Cσ A_j.

On `Q_{j-1}` both profiles are `1-b` and `u = b`. So there `Y'_j - X = b(Y - X)` and `Ỹ'_j - Y'_j = b(Ỹ - Y'_j)`, and both differences have mean squared gradients of at most `b² A_j/b = b A_j`. Go from `X` to `Y` by way of `Y'_j`, `Ỹ'_j` and `μ`, use (4) for the last two steps, and `(a_1+...+a_4)² ≤ 4Σa_i²`:

    W_{j-1}² ≤ 8 b A_j + C (Ent(Ỹ'_j|μ) + r^{-10}).

With (7) for `j-1` this gives `A_{j-1} ≤ 16 b² A_j + C(D_j + (j+1)^4 U + σ A_j) ≤ A_j/8 + C(D_j + (j+1)^4 U)`.

Let `S_A = Σ_{j=1}^J 2^{-j} A_j` and `S_D = Σ_{j=1}^J 2^{-j} D_j`. Since `A_J ≤ r^5`, and `J ≥ C log r`, `2^{-J} A_J ≤ 1`. Multiply by `2^{-j}` and sum: the left side is at least `(S_A - 1)/2`, so `S_A ≤ C(S_D + U)`. Now multiply (8) by `2^{-j}` and sum, with `Φ(Y'_j) = U* - D_j`:

    (1-2^{-J}) (log Z_1 - log Z_id - U* + F*) ≤ -S_D + C U + Cσ S_A ≤ -(1 - Cσ) S_D + C U ≤ C U,

since `σ` is small for `r ≥ r_0`. This is the claim. ∎

*Where the constants come from.* `b` and `p` are numbers. `M` is chosen after them, `ε_0` and `θ` after `M`. `r_0` comes last. It need not depend on `ε`, since `r ≤ e^{cκε²}` gives `ε κ^{1/2} ≥ 1`.

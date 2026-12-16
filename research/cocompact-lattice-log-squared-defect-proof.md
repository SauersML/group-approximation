---
rg: 2
id: cocompact-lattice-log-squared-defect-proof
kind: route
title: Push a Bott bundle forward from a congruence cover of large injectivity radius
target: cocompact-lattice-almost-reps-far-at-log-squared-defect
requires: []
---
Let `d = dim Y = 2m > 0`. `Y` is simply connected with nonpositive curvature. `N = Γ\Y` is a closed manifold, oriented because `G` is connected. `C, c`
denote positive constants that depend only on `Γ`, `X`, `R` and the choices below, not on the parameter `L`. Curvature is measured in operator norm.

1. **Covers.** For every `L ≥ 1` there is a finite-index normal subgroup `Γ_L` with `[Γ : Γ_L] ≤ e^(CL)` that contains no nontrivial element of word
   length at most `L`. Proof: choose an integer `s ≥ 1` such that `s` times every entry of every generator and of its inverse lies in `O_F`. For `γ ≠ 1` of length at
   most `L`, some entry `w` of `γ − 1` is nonzero, and `s^L w ∈ O_F` has norm at most `e^(C_1 L)` in absolute value. Choose a rational prime
   `q > max(s, e^(C_1 L))` with `q ≤ C e^(CL)`, and a prime `P` of `O_F` over `q`. `P` does not contain `s`. If `w` were
   zero mod `P`, then `Norm(P) ≥ q` would divide the norm of `s^L w`, a nonzero integer of absolute value at most `e^(C_1 L)`, which is false.
   So the kernel `Γ_L` of reduction mod `P` contains no such `γ`. Its index is at most `|GL_t(O_F/P)| ≤ q^(t^2 [F:Q])`.
2. **Injectivity radius.** Let `D ⊂ Y` be compact with `ΓD = Y`. For `y = gu`, `u ∈ D`, and `1 ≠ γ ∈ Γ_L`, the element `g^(-1)γg` is in `Γ_L` and is
   nontrivial, so its word length is more than `L`. By the Švarc-Milnor lemma `d(y, γy) = d(u, g^(-1)γg u) ≥ cL − C`. So for large `L` every ball of
   radius `ρ = c'L` in `Y` embeds in `N_L = Γ_L\Y`.
3. **The bundle on the cover.** Fix a smooth map `f_1 : R^d -> S^d` of degree one that is constant outside the unit ball, and a Hermitian bundle `B` on
   `S^d` with a unitary connection and `∫ ch_m(B) = 1` (Bott). Fix `y_0 ∈ Y`. The inverse exponential map at `y_0` is 1-Lipschitz, because the
   curvature is nonpositive. So `f(y) = f_1(exp^(-1)(y)/ρ)` is smooth, `C/ρ`-Lipschitz and constant outside the ball `B(y_0, ρ)`. Pull `B` back to this
   ball and extend it by the trivial flat bundle over the rest of `N_L`. This gives a Hermitian bundle `E` on `N_L` with a unitary connection, of rank
   `b = rank B`, with curvature at most `C/ρ^2` and `∫_(N_L) ch_m(E) = ±1`.
4. **Push forward.** Let `V` be the direct image of `E` under the covering `N_L -> N`, with the direct sum connection. Its rank is `k = b[Γ : Γ_L]`, its
   curvature is at most `C/ρ^2`, and `∫_N ch_m(V) = ∫_(N_L) ch_m(E) = ±1`. By step 1, `log k ≤ log b + CL`, so `ρ = c'L ≥ c log k` for large `L`, and
   the curvature is at most `C (log k)^(-2)`. Also `k -> ∞` as `L -> ∞`, because `[Γ : Γ_L]` is at least the number of elements of length at most `L/2`.
5. **The map.** Lift `V` to a bundle `V~` on `Y`, on which `Γ` acts. Fix `u_0 ∈ Y`, identify the fibre of `V~` at `u_0` with `C^k`, and for each `x ∈ X`
   fix a smooth path `p_x` in `Y` from `x u_0` to `u_0`. Let `φ(x) ∈ U(k)` be the action of `x` from the fibre at `u_0` to the fibre at `x u_0`, followed
   by parallel transport along `p_x`. The connection is `Γ`-invariant, so for a word `w` in `X` with value `γ`, `φ(w)` is the action of `γ` from `u_0` to
   `γ u_0`, followed by transport along a path `p_w` from `γ u_0` to `u_0` that depends only on `w`. For `r ∈ R` the path `p_r` is a closed loop at `u_0`,
   and bounds a fixed piecewise smooth disc in `Y`. The holonomy of a unitary connection around the boundary of a disc differs from `1` by at most the
   area times the maximum of the curvature. So `‖φ(r) − 1‖ ≤ C (log k)^(-2)`.
6. **Far from representations.** Suppose `π : Γ -> U(k)` is a homomorphism with `‖φ(x) − π(x)‖ < ε_0` for all `x ∈ X`. Trivialize `V~`
   by parallel transport along geodesics from `u_0`. Then `Γ` acts on `Y × C^k` by `γ(y, v) = (γy, A_γ(y)v)` with
   `A_(γγ')(y) = A_γ(γ'y) A_γ'(y)`. Let `D'` be a compact neighbourhood of `D`, and let `Q ⊂ Γ` be the finite set of `γ` with `γD' ∩ D' ≠ ∅`. For
   `γ ∈ Q` and `y ∈ D'` with `γy ∈ D'`, `A_γ(y)` is the action of `γ` from `u_0` to `γu_0`, followed by transport along the geodesic from `γu_0` to `γy` and
   then along the geodesic from `γy` to `u_0`. Fix a word `w` for `γ`. This path and `p_w` have the same ends and lie in a fixed compact set, so they bound a
   disc of bounded area, and `‖A_γ(y) − φ(γ)‖ ≤ C/ρ^2`, where `φ(γ)` means `φ(w)`. Also
   `‖φ(γ) − π(γ)‖ ≤ C ε_0`.
   Take a smooth `χ : Y -> [0,1]` with support in `D'` and `Σ_γ χ(γ^(-1)y) = 1`, and put
   `h(y) = Σ_γ χ(γ^(-1)y) A_γ(γ^(-1)y) π(γ)^(-1)`. Substituting `γ = gγ'` gives `h(gy) = A_g(y) h(y) π(g)^(-1)`. So `h` is a bundle map over `N` from the
   flat bundle `Y ×_Γ C^k` of `π` to `V`. For `y ∈ D` only `γ ∈ Q` contribute, so `‖h(y) − 1‖ ≤ C/ρ^2 + C ε_0`. If `ε_0` is small, depending only on
   the constants, and `L` is large, then this is less than `1`. So `h` is invertible on `D`, and by equivariance everywhere.
   Then `V` is isomorphic to a flat bundle, and `∫_N ch_m(V) = 0`. This contradicts step 4.
7. Apply this to `L = 1, 2, 3, ...` from some point on, and pass to a subsequence along which `k` increases.

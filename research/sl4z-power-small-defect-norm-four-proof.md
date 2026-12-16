---
rg: 2
id: sl4z-power-small-defect-norm-four-proof
kind: route
title: Correct the map in Schatten p-norm and use the Magee-de la Salle fixed vector
target: sl4z-block-sl2-norm-four-at-power-small-defect
requires: [higher-rank-lattices-are-schatten-p-stable, sl4z-representations-have-sl2-invariant-vectors]
---
1. `SL_2(Z)` is not amenable, so `κ < 4` by Kesten. Put `η = (4 − κ)/16`, and let `ε = ε(p, η)` be given by
   `higher-rank-lattices-are-schatten-p-stable` for `Γ = SL_4(Z)`.
2. Suppose `‖φ(r) − 1‖ < ε k^(-1/p)` for all `r ∈ R`. Then a homomorphism `π : SL_4(Z) -> U(k)` has `‖φ(x) − π(x)‖ < η` for `x ∈ X`. By
   `sl4z-representations-have-sl2-invariant-vectors` the block `SL_2(Z)` fixes a unit vector `v` of `π`, so
   `π(S) + π(S)* + π(T) + π(T)*` sends `v` to `4v`. Hence `‖z_φ‖ > 4 − 4η = 4 − (4 − κ)/4 > (4 + κ)/2`. This proves the statement with `c_p = ε`.
3. **Consequence.** The embedding is isometric, so `limsup ‖z_(φ_n)‖ = κ < (4 + κ)/2`, and the statement applies for all large `n`:
   `δ_n ≥ c_p k_n^(-1/p)`. In particular `δ_n > 0`. Since `δ_n -> 0`, also `k_n -> ∞`. Taking logarithms,
   `log(1/δ_n) ≤ (1/p) log k_n + log(1/c_p)`, so the `limsup` of `log(1/δ_n)/log k_n` is at most `1/p`. This holds for every finite `p > 1`.

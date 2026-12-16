---
rg: 2
id: sl4z-frobenius-small-defect-norm-four-proof
kind: route
title: Correct the map to a genuine representation in Frobenius norm and use the Magee-de la Salle fixed vector
target: sl4z-block-sl2-norm-four-at-frobenius-small-defect
requires: [blsw-real-lattice-frobenius-stability, sl4z-representations-have-sl2-invariant-vectors]
---
1. **Stability applies.** `SL_4(R)` is simple of real rank 3 and is not of Hermitian type, so
   `blsw-real-lattice-frobenius-stability`, item 5, says that `SL_4(Z)` is Frobenius stable. `SL_4(Z)` is finitely
   presented, so this is a uniform statement: for every `η > 0` there is `ε > 0` such that every `φ : X -> U(k)` with
   `‖φ(r) − 1‖_F < ε` for all `r ∈ R` has a homomorphism `π : SL_4(Z) -> U(k)` with `‖φ(x) − π(x)‖_F < η/4` for `x ∈ X`.
2. **Genuine representations.** `π` has dimension `k ≥ 1`. By `sl4z-representations-have-sl2-invariant-vectors` the block
   `SL_2(Z)` fixes a unit vector `v`, so `π(S) + π(S)* + π(T) + π(T)*` sends `v` to `4v`.
3. **Compare.** The operator norm is at most the Frobenius norm. So `z_φ` differs from that sum by less than `4 · η/4 = η`
   in operator norm, and `‖z_φ‖ > 4 − η`.
4. **Consequence.** `SL_2(Z)` is not amenable, so `κ < 4` by Kesten. Take `η = (4 − κ)/4` and its `ε`. If
   `‖z_φ‖ ≤ (4 + κ)/2 = 4 − 2η`, then `‖φ(r) − 1‖_F ≥ ε` for some `r`. For a matrix `A` of rank `m`,
   `‖A‖_F ≤ m^(1/2) ‖A‖`, and `m ≤ k`. Put `c = ε`.
5. **Embeddings.** Let `(φ_n)` be unitary lifts on `X` of a unital embedding of `C*_r(SL_4(Z))` into a matrix corona. The
   embedding is isometric, so `limsup ‖z_(φ_n)‖ = κ < (4 + κ)/2`, and step 4 applies for all large `n`.

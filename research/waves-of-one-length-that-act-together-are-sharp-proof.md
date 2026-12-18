---
rg: 2
id: waves-of-one-length-that-act-together-are-sharp-proof
kind: route
title: "Each wave of one length can act together with only two others, and the bilinear estimate for crossing arcs bounds every triple by its three masses"
target: waves-of-one-length-that-act-together-are-sharp
requires: []
---

`C` denotes constants that depend only on `k`.

**0. The estimate for waves that cross.** *Let `A`, `B` be fields in `L²` that are functions of `U` and move with it under translations, so that both belong to one ergodic law. Let their spectra lie in two arcs of the circle `|q| = k`, such that each direction in the first and each in the second differ by between 100 and 140 degrees. Then `E|A(0)B(0)|² ≤ C E|A|² E|B|²`.*

Let `ψ` be a Schwartz function with `|ψ| ≥ 1` on the unit disk whose Fourier transform has bounded support, and `ψ_l(x) = ψ(x/l)`. For almost every sample the Fourier transforms of `ψ_l A` and `ψ_l B` live within `C/l` of the two arcs. Two strips of this width that cross at an angle of at least 40 degrees have at most the area `C l^{-2}` in common, however they are shifted. So the Cauchy-Schwarz inequality for the convolution gives

    ∫ |ψ_l A|² |ψ_l B|² ≤ C l^{-2} ∫ |ψ_l A|² ∫ |ψ_l B|².

Divide by `l²` and let `l → ∞`. By the ergodic theorem the right side tends to a constant times `E|A|² E|B|²`, and the left side is in the limit at least `π E|A(0)B(0)|²`. This is a stationary form of the standard bilinear `L²` estimate (C. Demeter and S. Wu, arXiv:2505.09037v2, Proposition 1.7; K. Merz, *Some notes on restriction theory*, 2021, Proposition 7.2).

**1. Only waves that cross.** Split the circle into arcs of one degree and let `U = Σ U_i`. Since `U` is bounded, `E U³ = Σ_{i,j} E U_i U_j U`, and `U_j U` is in `L²`. Its spectrum lies in the sum of the arc `j` and the circle. So `E U_i U_j U = 0` unless a vector from the arc `i`, one from the arc `j` and one from the circle can have the sum 0. If they can, the directions in the two arcs differ by between 100 and 140 degrees. Call such pairs crossing. For them `U_i U_j` is in `L²`, by step 0.

**2. Small arcs.** Cut all arcs into equal arcs `α` of length at most `η`. Let `m_α = E|U_α|²`. By step 1, `E U³` is the sum of `E U_α U_β U_γ` over all triples with `α`, `β` in crossing arcs. As `U_α U_β` is in `L²`, such a term is 0 unless vectors from `α`, `β`, `γ` can have the sum 0. Call these triples admissible. Each arc belongs to at most `C` of them. By step 0, for fields `A_α`, `A_β`, `A_γ` with spectra in the three arcs,

**(1)** `|E A_α A_β A_γ| ≤ C (E|A_α|² E|A_β|² E|A_γ|²)^{1/2}`.

For numbers `a_α, b_α, c_α ≥ 0` the sum of `(a_α b_β c_γ)^{1/2}` over admissible triples is at most `C max_α a_α^{1/2} · (Σ b_α)^{1/2} (Σ c_α)^{1/2}`, by the Cauchy-Schwarz inequality.

**3. Only sharp waves count.** Let `ε > 0`, and let `F` be the finite set of all `K` with `E|M_K|² ≥ ε`. Let `V_α(x)` be the sum of `M_K e^{iK·x}` over `K` in `F ∩ α`, and `r_α = E|U_α - V_α|²`. In every admissible triple replace `U_α`, `U_β`, `U_γ` by `V_α`, `V_β`, `V_γ`, one after the other. By (1) and the last inequality the sum changes by at most `C max_α r_α^{1/2} E|U|²`. For `η → 0` the largest `r_α` tends to a number `≤ ε`, since outside `F` no point has more mass than `ε`. What remains is the sum of `E V_α V_β V_γ`. For small `η` it is the sum of `E M_K M_{K'} M_{K''}` over the ordered triples in `F` with sum 0, because a product with another sum has the mean 0. So

    E U³ = Σ_{K, K', K'' in F, K+K'+K''=0} E M_K M_{K'} M_{K''} + O(ε^{1/2}).

**4. The limit.** Each `K` belongs to exactly one triple, up to order. So by the same inequality the full series converges absolutely, and with `ε → 0` the formula follows. The product `M_K M_{K'} M_{K''}` does not change under shifts if `K + K' + K'' = 0`, so it is constant, as the law is ergodic. ∎

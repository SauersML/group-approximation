---
rg: 2
id: micro-supported-determinant-bound-forces-finiteness-proof
kind: route
title: Torsion elements supported on sets that S moves off themselves give a projection e with e t e = 0, and the trace bound finishes
target: micro-supported-determinant-bound-forces-finiteness
requires:
  - determinant-bound-forces-mod-p-trace-bound
---
**Item 1.** First let `K = F_p`. Suppose `X, Y ∈ M_d(F_p[G])` with `XY = I ≠ YX`. Put `C = I - YX`. Then `C ≠ 0`, `XC = 0`,
`CY = 0` and `C^2 = C`. Choose an entry `C_ij ≠ 0` and `h ∈ G` whose coefficient `c` in it is not `0`. Then

    c^(-1) h^(-1) C_ij = 1 + sum_(t ∈ S) c_t t,    S ⊆ G \ {1} finite, c_t ∈ F_p.

Take `e` for this `S`, and let `e'` be its reduction mod `p`. Then `e' c^(-1) h^(-1) C_ij e' = e'`. Let `f` be the row of
length `d` with `e' c^(-1) h^(-1)` in place `i` and `0` elsewhere, and `w` the column with `e'` in place `j` and `0` elsewhere.
So `f C w = e'`. Put

    P = diag(I_d, e),    u = [ X ; f C ],    v = [ Y , C w ].

These are the matrices of OpenAI's Proposition 2.2. Then `u v = [ XY , XCw ; fCY , fCCw ] = diag(I_d, e') = P'`, which factors through `d` columns. By item 1 of
`determinant-bound-forces-mod-p-trace-bound`, `d + tau(e) <= d`. But `tau(e) = tau(e* e) > 0` since `e ≠ 0`. This is a
contradiction, so `F_p[G]` is stably finite. Since `tau(P) = d + tau(e)`, the quantitative form there gives a matrix of size
`d + (d + 1)` and determinant `q^(-tau(e))`.

*Other fields.* Let `K` have characteristic `p`, and `X, Y ∈ M_d(K[G])` with `XY = I ≠ YX`. All coefficients lie in a finitely
generated subring `B` of `K`. Some coefficient `b` of `I - YX` is not `0`. The ring `B[1/b]` is finitely generated and not
zero, so it has a maximal ideal, and the residue field `k` is finite (Nullstellensatz). The images of `X, Y` over `k[G]`
satisfy `XY = I ≠ YX`. If `[k : F_p] = r`, then `k` embeds in `M_r(F_p)`, so `M_d(k[G])` embeds unitally in
`M_(dr)(F_p[G])`, which contradicts the first case.

**Item 2.** `X` has no isolated point: a homeomorphism that is the identity outside `{x}` is the identity. So nonempty open
sets are infinite. Let `S = {t_1, ..., t_s}`.
- *Points.* Choose `x_1, ..., x_s ∈ X` one after another so that the `2s` points `x_i, t_i x_i` are pairwise distinct. This is
  possible: `{x : t_i x ≠ x}` is open, and nonempty by faithfulness, so it is infinite, and only finitely many `x` have `x`
  or `t_i x` in a given finite set.
- *Sets.* Choose pairwise disjoint open neighbourhoods `O_i` of `x_i` and `O_i'` of `t_i x_i`, and put
  `U_i = O_i ∩ t_i^(-1) O_i'`. The `2s` open sets `U_i, t_i U_i` are nonempty and pairwise disjoint.
- *Projections.* Let `z_i ≠ 1` have finite order `n_i` prime to `p` and be the identity outside `U_i`. Then
  `z_i' = t_i z_i t_i^(-1)` is the identity outside `t_i U_i`. The `2s` elements `z_i, z_i'` commute. They generate the direct
  product of the cyclic groups they generate, since an element of one factor that is a product of elements of the others is
  the identity both on and off its set. Put

      p_i = (1/n_i) sum_k z_i^k,    p_i' = t_i p_i t_i^(-1) = (1/n_i) sum_k (z_i')^k,    e = prod_i p_i (1 - p_i').

  All factors are commuting projections in `Z_(p)[G]`, so `e = e* = e^2 ∈ Z_(p)[G]`.
- *Trace.* By the direct product decomposition, `tau(e) = prod_i (1/n_i)(1 - 1/n_i) > 0`. So `e ≠ 0`.
- *Vanishing.* `e` is a multiple of `1 - p_i'` on the right, and `t_i e t_i^(-1)` is a multiple of `t_i p_i t_i^(-1) = p_i'` on
  the left. So `e (t_i e t_i^(-1)) = 0`, and `e t_i e = e (t_i e t_i^(-1)) t_i = 0`.

For `S` empty take `e = 1`. If all `n_i = n`, then `tau(e) = ((n - 1)/n^2)^s`, and `n^(2s) e` is integral. ∎

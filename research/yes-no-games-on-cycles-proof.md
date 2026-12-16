---
rg: 2
id: yes-no-games-on-cycles-proof
kind: route
title: One conserved current runs around the cycle; where it flows the biases earn nothing, and where it vanishes the strategy is classical
target: yes-no-games-on-cycles-do-not-need-infinity
requires: [yes-no-games-tame-graphs-are-minor-closed]
---

## Part 1

**Lower bound.** Signs are symmetries in `M_1`, so `v_fin ≥ v_cl`. Let `u_i` be unit vectors in `R^n`, and let `C_1, ..., C_n` be selfadjoint matrices with `C_kC_l + C_lC_k = 2δ_kl` and trace 0 (Clifford matrices). Put `X_i = Σ_k u_i(k) C_k`. Then `X_i` is a symmetry with `tr(X_i) = 0`, and `tr(X_iX_j) = <u_i,u_j>`. So `F(X) = Σ r_i <u_i,u_{i+1}>`, and `v_fin ≥ v_0`.

**A best strategy.** The value `v_inf` is attained at some symmetries `X_i` in some `(M,τ)`: take strategies whose values tend to `v_inf` and form a tracial ultraproduct. Fix `i` and put `T_i = b_i + r_{i-1}X_{i-1} + r_iX_{i+1}`. The terms of `F` that contain `X_i` add up to `τ(X_iT_i)`. No symmetry in place of `X_i` does better, so `τ(X_iT_i) = τ(|T_i|)`. Hence `X_iT_i = |T_i|`. To see this, let `S = sgn(T_i)` with `sgn(0) = 1`, so that `S` is a symmetry that commutes with `T_i` and `T_i = S|T_i|`. Then `(S - X_i)^2 = 2 - SX_i - X_iS`, and `τ(|T_i|(S - X_i)^2) = 2τ(|T_i|) - 2τ(X_iT_i) = 0`. So `(S - X_i)|T_i|^{1/2} = 0`, hence `X_i|T_i| = S|T_i| = T_i` and `X_iT_i = |T_i|`. In particular `X_iT_i` is selfadjoint, so `X_i` commutes with `T_i`.

**The current.** Put `K_i = r_i(X_iX_{i+1} - X_{i+1}X_i)`. That `X_i` commutes with `T_i` says `r_{i-1}(X_iX_{i-1} - X_{i-1}X_i) + r_i(X_iX_{i+1} - X_{i+1}X_i) = 0`, that is `K_i = K_{i-1}`. So all `K_i` are one operator `K`. From `X_i^2 = 1` we get `X_i(X_iX_{i+1} - X_{i+1}X_i) = -(X_iX_{i+1} - X_{i+1}X_i)X_i`. So

    X_iK = -KX_i   for every i.

Hence `K*K = -K^2` commutes with all `X_i`, and so do `|K|` and the projection `p` onto the kernel of `K`. Therefore

    F(X) = F_p + F_{1-p},

where `F_p`, `F_{1-p}` are given by the same formula with `τ(p · )` and `τ((1-p) · )` in place of `τ`. We show `F_p ≤ τ(p)v_cl` and `F_{1-p} ≤ τ(1-p)v_0`. This gives `v_inf ≤ max(v_cl, v_0)`. If `p = 0` or `p = 1`, one of the two parts is 0 and there is nothing to show for it.

**Where the current flows.** Work in the algebra `(1-p)M(1-p)` with the trace `τ' = τ/τ(1-p)`. There `K = V|K|` with a unitary `V`, and `|K|` is injective and commutes with all `X_i`. From `X_iV|K| = -V|K|X_i = -VX_i|K|` we get `X_iV = -VX_i`. So `τ'(X_i) = τ'(V*X_iV) = -τ'(X_i)`, and `τ'(X_i) = 0`. The biases contribute nothing. The numbers `τ'(X_iX_j)` are the inner products of the unit vectors `X_i` in the real Hilbert space of selfadjoint elements of `L^2(τ')`. These `n` vectors span a space of dimension at most `n`. So `Σ r_iτ'(X_iX_{i+1}) ≤ v_0`.

**Where the current vanishes.** Work in `pMp` with `τ' = τ/τ(p)`. There `X_i` and `X_{i+1}` commute whenever `r_i ≠ 0`.

Suppose first that all `r_i ≠ 0`. Each commuting pair `X_i, X_{i+1}` has a joint law, a probability measure on `{1,-1}^2`, and these laws agree on single symmetries. We show that there are random signs `x_1, ..., x_n` on one probability space with the same laws of all pairs `(x_i, x_{i+1})`. By Theorem 1 of Araújo, Quintino, Budroni, Terra Cunha and Cabello (*All noncontextuality inequalities for the n-cycle scenario*, arXiv:1206.3212) this holds, for `n ≥ 3` and pair laws that agree on single signs, if

    Σ_i g_i τ'(X_iX_{i+1}) ≤ n - 2   for all signs g_i with an odd number of g_i = -1.

Let such `g_i` be given. Then `V_i = g_iX_iX_{i+1}` is a symmetry, because the two factors commute, and `V_1V_2 ··· V_n = (Π g_i) X_1X_2X_2X_3 ··· X_nX_1 = -1`. Let `Q_i` be the projection onto the kernel of `V_i + 1`. A vector in the kernel of all `Q_i` is fixed by all `V_i`, hence by their product `-1`, so it is 0. So the supremum of the `Q_i` is 1, and since a trace is subadditive on suprema of projections, `Σ τ'(Q_i) ≥ 1`. Therefore `Σ τ'(V_i) = Σ (1 - 2τ'(Q_i)) ≤ n - 2`.

So the value on `pMp` is the average of `Σ b_ix_i + Σ r_ix_ix_{i+1}` over the random signs, and it is at most `v_cl`.

If some `r_i = 0`, the pairs with `r_i ≠ 0` form disjoint paths (some may be single vertices). Along a path, laws of neighbouring pairs that agree on single vertices always come from random signs (a Markov chain), and different paths may be taken independent. The conclusion is the same. This proves part 1. ∎

## Part 2

By part 1 of `yes-no-games-tame-graphs-are-minor-closed` it is enough to treat a block `H`, and minors of `H` are minors of the graph. If `H` is a cycle, use part 1 above. If `H` has no `C_5` minor, use part 3 of that entry. In the remaining case `H` is 2-connected and is not a cycle. It has a `C_5` minor, hence a cycle `C` of length at least 5, because `C_5` has maximum degree 2. We show that the 5-cycle with a chord is a minor of `H`.

Since `H` is 2-connected and not equal to `C`, there is a path `P` in `H` that has two different end vertices `x, y` on `C`, no other vertex on `C`, and no edge of `C`. (If `C` contains all vertices of `H`, take an edge of `H` outside `C`. Otherwise take a vertex outside `C` and two paths from it to `C` that share only this vertex.) Let `x, y` divide `C` into arcs of lengths `s ≤ t`, so `s + t ≥ 5`, and let `P` have length `q ≥ 1`.

- If `s ≥ 2`, then `t ≥ 3`. Contract `P` to one edge and the arcs to paths of lengths 2 and 3. This is a 5-cycle with a chord.
- If `s = 1`, then `t ≥ 4`, and `q ≥ 2` because `H` has no double edges. Contract `P` to a path of length 2 and the long arc to a path of length 3. They form a 5-cycle, and the short arc is a chord. ∎

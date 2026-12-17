---
rg: 2
id: best-models-lose-at-most-a-factor-when-n-drops-by-one-pf
kind: route
title: "The finite subgroup cuts the space into multiplicity spaces, all smaller than n, and the commuting copy is still far from trivial on one of them"
target: best-models-lose-at-most-a-factor-when-n-drops-by-one
requires: []
---

`C_1, C_2, ...` are constants that depend only on the presentation, `K`, `i` and the words chosen below, not on `n`. Let `F` be the free group on `S`. If a word is a product of `A` conjugates of relators and their inverses, its value at `U` is within `A e(U)` of 1.

**1. The gap.** `G` is perfect, so in `F` each `s` in `S` is a product, in some order, of at most `k` commutators of words of length at most `L` and at most `m` conjugates of relators or their inverses. As `||[a,b] - 1|| ≤ 2 ||a - 1|| ||b - 1||` for unitary matrices, `d ≤ Q d^2 + m e` with `Q = 2 k L^2`. If `e ≤ 1/(8Qm)`, the solutions of this inequality are `d ≤ 2me` and `d ≥ 1/(2Q)`. Put `d_0 = 1/(2Q)` and `e_0 = min(1/(8Qm), d_0/(8m))`. So `e ≤ e_0` implies

    (1)   d ≤ 2me ≤ d_0/4      or      d ≥ d_0.

`f(n)` is a minimum, because the set is compact, and it isn't empty: `U_s = -1` has `d = 2`.

**2. It is enough to treat small errors.** Always `f ≤ 2`. So if `f(n) ≥ e_1` for a constant `e_1 > 0`, then `f(n-1) ≤ (2/e_1) f(n)`. Let `U` be a best model of size `n`, with `e = e(U) = f(n) < e_1`, where `e_1` is a small constant that is chosen at the end.

**3. The finite subgroup.** Choose a word `k'` for each `k` in `K`, and put `u_k = k'(U)`. Then `||u_k u_l - u_(kl)|| ≤ C_1 e`. For small `e` there is a unitary representation `π` of `K` on `C^n` with `||π(k) - u_k|| ≤ C_2 e` for all `k` (D. Kazhdan, On ε-representations, Israel J. Math. 43, 1982, for amenable groups; for finite groups it is a standard averaging argument).

*`π` isn't trivial.* `G` is the normal closure of `K`. So each `s` in `S` is, up to a bounded number of relators, a product of a bounded number of conjugates of words `k'`. If `π` were trivial, we would get `d(U) ≤ C_3 e`, which is less than `d_0` for small `e`. But `d(U) ≥ d_0`.

**4. The pieces.** The group ring `C[K]` is a sum of matrix algebras, one for each irreducible representation `σ`, of size `dim σ`. Choose in it minimal self-adjoint projections `a_1, a_2, ...`, `dim σ` of them for each `σ`, that are orthogonal to each other and add up to 1. Then the `p_j = π(a_j)` are orthogonal projections with sum 1, and the rank of `p_j` is the multiplicity `m_σ` of its `σ` in `π`. We have `Σ m_σ dim σ = n`. As `K` is perfect, `dim σ ≥ 2` for `σ` not trivial, so there `m_σ ≤ n/2 ≤ n-1`. As `π` isn't trivial, some nontrivial `σ` occurs, so the multiplicity of the trivial representation is at most `n-2`. So all `p_j` have rank at most `n-1`.

**5. The copy respects the pieces.** Choose a word `i'(s)` for `i(s)` and put `T_s = i'(s)(U)`. In `G` the element `i(s)` commutes with `K`, so `||[T_s, u_k]|| ≤ C_4 e`, and `||[T_s, p_j]|| ≤ C_5 e` for all `s` and `j`. So `Σ_j p_j T_s p_j` is within `C_6 e` of `T_s`. For small `e` its unitary part `W_s` is within `2 C_6 e` of `T_s`, and it commutes with all `p_j`. The words `r(i'(s))` are trivial in `G`, so `e(T) ≤ C_7 e` and `e(W) ≤ C_8 e`.

**6. The copy is far from trivial.** By (1), for small `e`, either `d(T) ≤ 2m C_7 e` or `d(T) ≥ d_0`. In the first case we use that `G` is the normal closure of `i(G)`: each `s` in `S` is, up to a bounded number of relators, a product of a bounded number of conjugates of words `i'(t)` and their inverses with `t` in `S`. So `d(U) ≤ C_9 e < d_0`, a contradiction. So `d(T) ≥ d_0`, and `d(W) ≥ d_0 - 2 C_6 e > d_0/4`.

**7. One piece is a good model.** `W` is the direct sum of its restrictions to the images of the `p_j` that aren't 0. For one of them, of size `q`, the value of `d` is `d(W) > d_0/4`. Its error is at most `C_8 e ≤ e_0`. By (1) its `d` is at least `d_0`. So `f(q) ≤ C_8 e = C_8 f(n)`. By step 4 `q ≤ n-1`, and `f` never increases. So `f(n-1) ≤ f(q) ≤ C_8 f(n)`. Take `e_1` so small that all steps hold, and `C = max(C_8, 2/e_1)`. QED

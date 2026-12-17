---
rg: 2
id: powers-never-return-at-one-price-proof
kind: route
title: "Close to the trivial model the word turns by a tiny angle, and the angle can be made exactly pi/m"
target: powers-never-return-at-one-price
requires: []
---

Notation as in the claim. `l` is the largest length of a word in `R`. For unitary matrices `||AB - 1|| ≤ ||A - 1|| + ||B - 1||` and `||A^-1 - 1|| = ||A - 1||`. Hence `||q(V) - 1|| ≤ |q| |V - 1|` for every word `q` of length `|q|`, and

    Def(V) ≤ l |V - 1|.                                                           (2)

The norm is invariant under conjugation by unitaries. So a product of at most `B` conjugates of words of length at most `B` satisfies (1) with `L = B^2`.

**Step 1. A path on which `w` moves.** For `X = (X_s)` in `su(2)^S` and real `t` put `V(t) = (exp(t X_s))` and `f_X(t) = tr w(V(t))`. The trace of an element of `SU(2)` is real and at most 2, and it is 2 only for the element 1. So `f_X` is a real-analytic function with `f_X ≤ 2` and `f_X(0) = 2`.

For some `X` it is not constant. Otherwise `w(V) = 1` for all `V` in `SU(2)^S`, because `exp` maps `su(2)` onto `SU(2)`. But `SU(2)` contains free groups of every finite rank: `SO(3)` contains a free group of rank 2 (Hausdorff), free generators lift to free generators in `SU(2)`, and a free group of rank 2 contains free groups of every finite rank. On free generators `w` is not 1. Fix such an `X` and write `f`, `V(t)`.

**Step 2. The angle.** The zeros of the analytic function `2 - f` are isolated. So there is `t_0 > 0` with `f(t) < 2` for `0 < t ≤ t_0`. Let `θ(t) = arccos(f(t)/2)`, a number in `[0, π]`. The eigenvalues of `w(V(t))` are `exp(iθ(t))` and `exp(-iθ(t))`. The function `θ` is continuous, `θ(0) = 0`, and `θ(t) > 0` for `0 < t ≤ t_0`.

Let `α` be a number with `0 < α < θ(t_0)`. By the intermediate value theorem there is a smallest `t` in `(0, t_0)` with `θ(t) = α`; call it `t[α]`. If `0 < s ≤ t_0` and `α < θ(s)`, then `t[α] < s`. So `t[α] → 0` as `α → 0`.

**Step 3. Theorem 1.** For `m` in `M` with `π/|m| < θ(t_0)` let `V_m = V(t[π/|m|])`. The eigenvalues of `w(V_m)^m` are `exp(iπ)` and `exp(-iπ)`, so `w(V_m)^m = -1`. As `|m| → ∞` in `M`, `V_m → 1`. So `Def(V_m) → 0` by (2), and `x_m(V_m) → 1` by (1). Hence `||x_m(V_m) - w(V_m)^m|| = ||x_m(V_m) + 1|| → 2`. QED

**Step 4. Theorem 2.** Let `-a t^j` be the first term of the power series of `f(t) - 2` at 0, with `a ≠ 0` and `j ≥ 1`. As `f ≤ 2` on both sides of 0, `a > 0` and `j` is even, `j = 2ρ`. From `2 - f(t) = 2 - 2 cos θ(t)` we get `θ(t) / t^ρ → sqrt(a)` for `t → 0` from above. So `t[π/|m|] ≤ A |m|^(-1/ρ)` for a constant `A` and all large `|m|`, and `|V_m - 1| ≤ A' |m|^(-1/ρ)` for another constant `A'`. If `||x_m(U) - w(U)^m|| ≤ C_m Def(U)` for all `U` in `SU(2)^S`, take `U = V_m`. For large `|m|` the left side is at least 1 by step 3, and the right side is at most `C_m l A' |m|^(-1/ρ)` by (2). QED

**Step 5. Theorem 3.** Suppose `U` is visible, of size `n`. The matrices `W_m = U ⊕ V_m` of size `n + 2` satisfy `Def(W_m) = max(Def(U), Def(V_m)) < d` for large `|m|`, and `||w(W_m) - 1|| ≥ ||w(U) - 1|| > c`. So they are visible. But `||x_m(W_m) - w(W_m)^m|| ≥ ||x_m(V_m) - w(V_m)^m||`, which tends to 2 and so is larger than `κ` for some `m` in `M`. This contradicts the assumption.

For the last sentence of the theorem let `S` have at least two elements and fix this `m`. The set of all `W` in `U(n+2)^S` that are visible and satisfy `||x_m(W) - w(W)^m|| > κ` is open, because both conditions are strict inequalities between continuous functions, and it contains `W_m`. The irreducible tuples are dense in `U(n+2)^S`: the pairs of a unitary matrix with different eigenvalues and one that has no zero entry in an eigenbasis of the first are dense, and such a pair is irreducible, because a projection that commutes with the first matrix is diagonal in this basis, and a diagonal projection that commutes with a matrix without zero entries is 0 or 1. So the open set contains an irreducible tuple, against the assumption. QED

**Step 6. Corollary 1.** Use steps 1 and 2 for `v` in place of `w`. For `k` in `K` with `|k|` large let `V_k = V(t[π/|ek|])`. The eigenvalues of `Y_k = v(V_k)^k` are `exp(iπ/|e|)` and its inverse, so `Y_k^e = -1`. Write `u(x) = g_0 x^(e_1) g_1 ... x^(e_p) g_p`. As `V_k → 1`, all `g_i(V_k) → 1`. So the value of `u(v^k)` at `V_k` differs from `Y_k^(e_1 + ... + e_p) = Y_k^e = -1` by at most the sum of the `||g_i(V_k) - 1||`, which tends to 0. But `Def(V_k) → 0`. QED

**Step 7. Corollary 2.** Let `E` be the sum of the `|e_s(q)|`, and suppose `E > 0`. Put `V_s = exp(iπ/E)` if `e_s(q) > 0`, its inverse if `e_s(q) < 0`, and `V_s = 1` if `e_s(q) = 0`. Then `q(V) = exp(iπ) = -1`, and `Def(V) ≤ l |V - 1| ≤ l π/E`. So `2 ≤ C l π/E`. QED

---
rg: 2
id: schatten-classes-nest-modulo-nilpotent-kernels-proof
kind: route
title: Commutators add reciprocal exponents by Hoelder, and exterior powers turn Frobenius and trace norms into normalized trace and operator norm
target: schatten-classes-nest-modulo-nilpotent-kernels
requires: []
---

**One sequence for all elements.** Enumerate `G = {g_1, g_2, ...}`. For each `g_i != 1` take a sequence that does not kill `g_i` and pass
to a subsequence with `||phi^i_n(g_i) - 1||_q >= c_i > 0`. Let `psi_k` be the direct sum of a trivial representation and of `phi^i_n` over `i <= k` with `g_i != 1`, for one
`n = n(k)` so large that `||psi_k(x)psi_k(y) - psi_k(xy)||_q <= 1/k` for all `x, y` in `{g_1, ..., g_k}`. This is possible, because for fixed `k` the
left side is a fixed continuous function, zero at zero, of the `k` separate defects. The norm of a direct sum is at least the norm of
each summand, so `||psi_k(g_i) - 1||_q >= c_i` for `k >= i`.

**1.** Fix one sequence `phi_n` for `q` that kills no `g != 1`. For `s >= q` put `N_s = {g : ||phi_n(g) - 1||_s -> 0}`. The defects tend to
`0` in `S_s`, because `||.||_s <= ||.||_q`. So `N_s` is a normal subgroup, `N_s <= N_r` for `s <= r`, and `N_q = 1`. Put `N = N_r`. Composing
with a section `G/N -> G` gives an `S_r`-asymptotic homomorphism of `G/N` that kills no nontrivial element. So `G/N` is in `F_r`.

*Torsion.* Let `g` be in `N_r` with `g^m = 1` and put `u = phi_n(g)`. Then `||u - 1||_op -> 0`, and
`u^m - 1 = (u - 1)(1 + u + ... + u^(m-1))`. The second factor tends to `m` in operator norm, so `||u - 1||_q <= (2/m)||u^m - 1||_q` for large
`n`. The right side tends to `0`, because `u^m - phi_n(g^m)` and `phi_n(1) - 1` do. So `g` is in `N_q = 1`.

*Nilpotency.* Let `r < infinity`, let `x` be in `N_a` and `y` in `N_b` with `a, b` finite, and `1/c = 1/a + 1/b`. By Hoelder's inequality
`||AB||_c <= ||A||_a ||B||_b`, valid for all positive exponents (Horn's inequality for singular values), and since a sum of two terms costs
at most a constant factor in a quasi-norm,

```text
phi_n(x)phi_n(y) - phi_n(y)phi_n(x) = [phi_n(x) - 1, phi_n(y) - 1] -> 0   in S_c.
```

The defects tend to `0` in `S_q`, so the commutator of `x` and `y` is in `N_s` with `s = max(c, q)`. Let `gamma_j` be the lower central series of
`N_r`, with `gamma_1 = N_r`. By induction `gamma_j <= N_s` with `s = max(r/j, q)`: if `r/j >= q`, a commutator of an element of `gamma_j` with one of
`N_r` lies in `N_s` with `s = max(r/(j+1), q)`, and if `r/j < q` then already `gamma_j <= N_q = 1`. For `j = ceil(r/q)` we get
`gamma_j <= N_q = 1`. So `N_r` is nilpotent of class at most `ceil(r/q) - 1`.

**2.** If `N_r != 1`, its centre is a nontrivial torsion-free abelian normal subgroup of `G`.

**3.** For `U` in `U(d)` with eigenvalues `e^(i theta_j)`, `-pi < theta_j <= pi`, let `Lambda(U)` be the induced unitary on the exterior algebra
of `C^d`, of dimension `2^d`. `Lambda` is a homomorphism. Its eigenvalues are `e^(i theta_S)` with `theta_S = sum_(j in S) theta_j`, over all
subsets `S`. So its normalized trace is `prod_j (1 + e^(i theta_j))/2`.

*`F_2`.* `Phi(U) = Lambda(U) tensor conj(Lambda(U))` has normalized trace `prod_j cos^2(theta_j/2)`. Put
`sigma = sum_j sin^2(theta_j/2) = ||U - 1||_2^2/4`. In the normalized Hilbert--Schmidt norm,
`||Phi(U) - 1||^2 = 2 - 2 prod_j (1 - sin^2(theta_j/2))`, and therefore

```text
2(1 - e^(-sigma)) <= ||Phi(U) - 1||^2 <= 2 sigma.
```

`Phi` is a homomorphism and `||Phi(U) - Phi(V)|| = ||Phi(V^*U) - 1||`. So composing an `S_2`-asymptotic homomorphism with `Phi` gives an
asymptotic homomorphism in the normalized Hilbert--Schmidt norm that kills the same elements. Apply this to one
sequence as in the first paragraph, for which `liminf ||psi_k(g) - 1||_2 > 0` for every `g != 1`. The result embeds `G` in a metric ultraproduct of
finite unitary groups with normalized Hilbert--Schmidt norms, so `G` is hyperlinear.

*`F_1`.* From `|e^(i theta) - 1| >= 2|theta|/pi` for `|theta| <= pi`, `||Lambda(U) - 1||_op <= sum_j |theta_j| <= (pi/2)||U - 1||_1`. Conversely let
`||U - 1||_1 >= delta` with `0 < delta <= 1`. Then `sum_j |theta_j| >= delta`. Replacing `U` by its complex conjugate if necessary, the positive
`theta_j` sum to at least `c = delta/2`. Add them one at a time and stop when the sum reaches `c`. This gives a subset `S` with
`c <= theta_S <= c + pi <= 2 pi - c`. So `||Lambda(U) - 1||_op >= 2 sin(c/2) > 0`. Composing with `Lambda` turns an `S_1`-asymptotic
homomorphism into an operator-norm one that kills the same elements.

**4.** Let `G` be in `F_q` with `q < 2`. By 1 with `r = 2`, `G/N_2` is in `F_2`, hence hyperlinear by 3. So the hyperlinear residual of `G`
lies in `N_2`, which is torsion-free and nilpotent of class at most `ceil(2/q) - 1`. For `1 <= q < 2` this class is at most `1`. If `G` has no
nontrivial torsion-free abelian normal subgroup, then `N_2 = 1` by 2.

**5.** An `S_q`-asymptotic homomorphism is an operator-norm asymptotic homomorphism. So `||phi_n(h) - 1||_op -> 0`, and the torsion argument in
1 gives `||phi_n(h) - 1||_q -> 0`.

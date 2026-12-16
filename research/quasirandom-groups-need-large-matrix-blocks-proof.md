---
rg: 2
id: quasirandom-groups-need-large-matrix-blocks-proof
kind: route
title: Fourier transform of matrix-valued functions for the floor, random corners of irreducible representations for the exact fit
target: quasirandom-groups-need-large-matrix-blocks
requires: []
---
`Tr` is the trace, `tr = Tr/k` on `k x k` matrices, `||X||_HS^2 = Tr(X*X)`, and `||.||` is the operator norm.

## Lower bound (parts 1, 2 and the first half of 3)

Let `S = T - 1/n`. For `A, B, C: G -> M_k` put `Q = sum_(x,y,z) S(x,y,z) tr(A_x B_y C_z)`.

**Lemma.** `|Q| <= (nk/D)^(1/2) alpha beta gamma`, where `alpha^2 = sum_x tr|A_x|^2`, and `beta`, `gamma` are the same for `B`, `C`.

*Proof.* For an irreducible unitary representation `rho` of dimension `d_rho` let `A^(rho) = sum_x A_x ⊗ rho(x)`. Since `sum_rho (d_rho/n) Tr rho(g)` is `1` for `g = 1` and `0` otherwise,

`sum_(xyz=1) tr(A_x B_y C_z) = sum_rho (d_rho/(nk)) Tr( A^(rho) B^(rho) C^(rho) )`.

The trivial representation contributes `(1/n) tr( (sum A_x)(sum B_y)(sum C_z) )`, which is exactly what the term `-1/n` in `S` removes. So `Q` is the sum over nontrivial `rho`, and

`|Q| <= sum_(rho not 1) (d_rho/(nk)) ||A^(rho)|| ||B^(rho)||_HS ||C^(rho)||_HS`.

Parseval's formula is `sum_rho d_rho ||A^(rho)||_HS^2 = n sum_x Tr|A_x|^2 = nk alpha^2`. So `||A^(rho)||^2 <= ||A^(rho)||_HS^2 <= nk alpha^2/D` for nontrivial `rho`. By Cauchy-Schwarz the sum of `d_rho ||B^(rho)||_HS ||C^(rho)||_HS` is at most `nk beta gamma`. Together `|Q| <= (1/(nk)) (nk/D)^(1/2) alpha nk beta gamma`. QED

By Hölder on the `n` points of `G` with the trace `tr`, `alpha^2 <= n^(1/3) (sum_x tr|A_x|^3)^(2/3)`. So `alpha beta gamma <= n^(1/2) (a b c)^(1/3)` with `a = sum_x tr|A_x|^3` and so on. Now let `s` be a score. Apply this for each `i` and average. By Hölder `E_i (a_i b_i c_i)^(1/3) <= (E a_i)^(1/3) (E b_i)^(1/3) (E c_i)^(1/3) <= n W^3`. So

(1) `|sum S s| <= (nk/D)^(1/2) n^(1/2) n W^3 = n^2 W^3 (k/D)^(1/2)`.

On the other side `sum S T = n^2 (1 - 1/n)`. So

(2) `sum S (T - s) >= n^2 (1 - 1/n) - n^2 W^3 (k/D)^(1/2) = n^2 (1 - 1/n)(1 - theta)`

(for the real part, if `s` is not real).

*Part 1.* `sum |S| = n^2 (1 - 1/n) + (n^3 - n^2)/n = 2 n^2 (1 - 1/n)`. So the left side of (2) is at most `2 n^2 (1 - 1/n) max|T - s|`.

*Part 2.* `sum S^2 = n^2 - 2 n^2/n + n^3/n^2 = n^2 (1 - 1/n)`. By Cauchy-Schwarz the left side of (2) is at most `(sum S^2)^(1/2) (sum |T-s|^2)^(1/2)`. Divide by `sum S^2`.

*Part 3, first half.* If `s = T` then `theta >= 1`.

## Exact fits (second half of part 3, and part 4)

It is enough to find, for each irreducible unitary `rho` of dimension `d`, a score `s_rho(x,y,z) = Tr(rho(xyz))/d` of block size `k` with a cube bound `W_rho^3`. Choosing `rho` with probability `d^2/n` then gives the score `sum_rho (d^2/n) Tr(rho(xyz))/d = T`, with `W^3 <= sum_rho (d^2/n) W_rho^3 <= max W_rho^3`.

*Case d <= k.* Let `A_x = (k/d)^(1/3) (rho(x) ⊕ 0)`, and `B`, `C` the same. Then `tr(A_x B_y C_z) = (1/k)(k/d) Tr rho(xyz)`, and `tr|A_x|^3 = (1/k)(k/d) d = 1`.

*Case d > k.* Let `P, Q, R: C^k -> C^d` be independent random isometries with the unitarily invariant law, and put

`A_x = c P* rho(x) Q`, `B_y = c Q* rho(y) R`, `C_z = c R* rho(z) P`, `c^3 = (d/k)^2`.

As `E QQ* = (k/d) 1`, and the same for `P` and `R`, we get `E tr(A_x B_y C_z) = (c^3/k) E Tr(PP* rho(x) QQ* rho(y) RR* rho(z)) = (c^3/k) (k/d)^3 Tr rho(xyz) = Tr(rho(xyz))/d`.

The law of `M = P* rho(x) Q` does not depend on `x`, because `rho(x)Q` has the law of `Q`. It is the law of a `k x k` corner of a random unitary `d x d` matrix. `E tr(M*M) = (1/k) E Tr(PP* QQ*) = k/d`. For projections `p`, `q` of rank `k` and a random unitary `U` in dimension `d >= 2`,

`E Tr(p U q U* p U q U*) = ( 2k^3 - (k^4 + k^2)/d )/(d^2 - 1)`

(second moments of the unitary group; for `k = d` this is `d`). So `E tr|M|^4 = (2k^2 - (k^3 + k)/d)/(d^2 - 1) <= 2k^2/d^2`, since `d (k^2 + 1) >= 2k`. As `|M|^3 = |M| |M|^2`, Cauchy-Schwarz gives `E tr|M|^3 <= (k/d)^(1/2) (2k^2/d^2)^(1/2) = 2^(1/2) (k/d)^(3/2)`. So

`W_rho^3 = c^3 E tr|M|^3 <= (d/k)^2 2^(1/2) (k/d)^(3/2) = (2d/k)^(1/2)`.

If `k <= d_max`, all `W_rho^3` are at most `(2 d_max/k)^(1/2)`: in the first case because `1 <= (2 d_max/k)^(1/2)`. If `k >= d_max` only the first case occurs and `W = 1`.

*Finite width.* The scores and the cube bounds are finitely many averages of continuous functions over a compact set. By Carathéodory's theorem there is a probability measure with finite support and the same averages.

*Part 4.* Let `i = (x', y', z')` run uniformly through the `n^2` triples with product 1, and `A^i_x = n^(2/3)` if `x = x'` and `0` otherwise, in the same way for `B` and `C`. The score at a triple with product 1 is `n^(-2) n^2 = 1`, and `0` at all others. Each `x` occurs in `n` triples, so `E|A^i_x|^3 = n^(-2) n n^2 = n`.

## The numbers for A_5

For `k = 1` the constant is explicit: `|M|^2` has the law `Beta(1, d-1)` if `d >= 2`, so `W_rho^3 = d^2 E|M|^3 = d^2 Gamma(5/2) Gamma(d)/Gamma(d + 3/2) = f(d)`, with `f(1) = 1`, `f(3) = 2.057`, `f(4) = 2.438`, `f(5) = 2.770`. The irreducible representations of `A_5` have dimensions `1, 3, 3, 4, 5`, so `W^3 = (1 + 18 f(3) + 16 f(4) + 25 f(5))/60 = 2.44`. The lower bound is `(59/60) 3^(1/2) = 1.703`, and for `W = 1` the floor is `(1 - (60/59)/3^(1/2))/2 = 0.2064`. For a cyclic group take `k = 1`, `i` a uniformly random character and `A_x = B_x = C_x` its value at `x`.

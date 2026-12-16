---
rg: 2
id: linear-sofic-separation-one-half-proof
kind: route
title: Count intertwiners between a matrix and its inverse transpose, so that tensor squares push the largest eigenspace down to one half in every characteristic
target: linear-sofic-separation-one-half-over-every-field
requires: []
---

Notation as in the claim. The rank of a matrix does not change when the field is enlarged. So eigenvalues may be taken in an algebraic closure `L` of `K`, while all matrices below keep their entries in `K`.

## Step 1. Eigenspaces of tensor products

For `A` in `GL_n(L)`, `b` in `L^*` and `k >= 1` put

`a(b, k) = (dim ker (A - b)^k - dim ker (A - b)^(k-1)) / n`.

This is `1/n` times the number of Jordan blocks of `A` with eigenvalue `b` and size at least `k`. So `a(b, k) >= 0`, `a(b, k) <= a(b, 1) = dim ker(A - b)/n`, and the sum of all `a(b, k)` is `1`. Put `M(A) = max_b dim ker(A - b)/n`, the largest of the numbers `a(b, k)`.

**Lemma 1.** Let `A` be in `GL_n(L)`, `B` in `GL_r(L)` and `c` in `L^*`, with numbers `a(b, k)` for `A` and `a'(b, k)` for `B`. Then `dim ker(A tensor B - c) = n r sum_(b, k) a(b, k) a'(c/b, k)`.

*Proof.* Identify `L^n tensor L^r` with the `n x r` matrices `X`, so that `A tensor B` acts by `X -> A X B^T`. The kernel consists of the `X` with `A X = X (c B^(-T))`. It is the space of homomorphisms of `L[t]`-modules from `L^r` with `t = c B^(-T)` to `L^n` with `t = A`.
For `b` in `L^*` we have `c B^(-1) - b = -b B^(-1) (B - c/b)`, and the factors commute. So `c B^(-1)`, and its transpose `c B^(-T)`, have as many Jordan blocks of each size at `b` as `B` has at `c/b`. Between `L[t]/(t - b)^i` and `L[t]/(t - b')^j` the space of homomorphisms has dimension
`min(i, j)` if `b = b'`, and `0` otherwise. If the blocks of `A` at `b` have sizes `i_1, i_2, ...` and those of `B` at `c/b` have sizes `j_1, j_2, ...`, the sum of all `min(i_s, j_u)` is the sum over `k >= 1` of the number of `s` with `i_s >= k` times the number of `u` with `j_u >= k`. That is
`n a(b, k) r a'(c/b, k)`, summed over `k`. QED

The characteristic of `K` plays no role here.

**Lemma 2.** Put `u(A) = max(2 M(A) - 1, 0)`. Then `u(A tensor A) <= u(A)^2`.

*Proof.* The map `(b, k) -> (c/b, k)` permutes the index set. By Lemma 1 and the Cauchy-Schwarz inequality `dim ker(A tensor A - c)/n^2 <= sum a(b, k)^2 =: q` for every `c`, so `M(A tensor A) <= q`. Let `x = M(A)` be the largest `a(b, k)`. If `x < 1/2`, then `q <= x sum a(b, k) = x < 1/2` and `u(A tensor A) = 0`. If `x >= 1/2`,
then the other terms have sum `1 - x`, so `q <= x^2 + (1 - x)^2`, and `2 q - 1 <= 4 x^2 - 4 x + 1 = (2 x - 1)^2 = u(A)^2`. QED

## Step 2. Part 1

Let `A` be in `GL_n(K)` and `C = A + 1_n` (direct sum). Then `dim ker(C - 1) = dim ker(A - 1) + n = 2n - n l(A)`, and `dim ker(C - b) = dim ker(A - b) <= n` for `b != 1`. So `M(C) = 1 - l(A)/2` and `u(C) = 1 - l(A)`. Let `D` be the `2^m`-th tensor power of `C`. By Lemma 2, applied `m` times,
`u(D) <= (1 - l(A))^(2^m)`. Finally `l(D) = 1 - dim ker(D - 1)/(2n)^(2^m) >= 1 - M(D) >= 1 - (1 + u(D))/2`. This is part 1.

## Step 3. Part 2

For invertible matrices of the same size, `rank(P Q - R)/n = l(P Q R^(-1))`. Also `l(P + 1_n) = l(P)/2`, and `l(P tensor Q) <= l(P) + l(Q)`, because `P tensor Q - 1 = (P - 1) tensor Q + 1 tensor (Q - 1)`.

Let `F` and `eps > 0` be given; we may assume that `1` is in `F`. Let `delta` be the smallest `delta_g` for `g != 1` in `F`, or `1` if there is no such `g`. We may assume `delta <= 1`. Choose `m` with `(1 - delta)^(2^m) <= 2 eps`. Choose `phi_0 : N -> GL_n(K)` as in the definition, for `F` and `2^(-m) eps`. Let `chi(g)` be the
`2^m`-th tensor power of `phi_0(g) + 1_n`. For `g, h` in `F` the matrix `chi(g) chi(h) chi(gh)^(-1)` is the `2^m`-th tensor power of `phi_0(g) phi_0(h) phi_0(gh)^(-1) + 1_n`, so its length is at most `2^m (2^(-m) eps)/2 = eps/2`. By part 1, `l(chi(g)) >= 1/2 - eps` for `g != 1` in `F`.

Now let `phi(1) = 1` and `phi(g) = chi(g)` for `g != 1`. For `g = h = 1` the first estimate says `l(chi(1)) <= eps/2`. If `g = 1` or `h = 1`, then `phi(g) phi(h) = phi(gh)`. If `g, h != 1` and `gh = 1`, then the normalized rank of `phi(g) phi(h) - 1` is at most `eps/2 + l(chi(1)) <= eps`. In the other cases nothing has changed. This is part 2.

## Step 4. Part 3

Suppose that part 2 holds with some `c > 1/2` in place of `1/2`. Let `G` be a finite group. It is K-linear sofic by the regular representation, so for every `eps > 0` there is `phi : G -> GL_n(K)` with `rank(phi(g) phi(h) - phi(gh)) <= eps n` for all `g, h`, and `l(phi(g)) >= c - eps` for all `g != 1`. Let `W` be the intersection of the kernels
of all `phi(g) phi(h) - phi(gh)`. Its codimension is at most `|G|^2 eps n`. For `v` in `W` and `x` in `G`,

`phi(g) phi(h) phi(x) v = phi(g) phi(hx) v = phi(ghx) v = phi(gh) phi(x) v`,

so `phi(x) v` is in `W`. So `phi` restricts to a map `rho : G -> GL(W)` with `rho(g) rho(h) = rho(gh)`, a representation. For `g != 1`

`rank(rho(g) - 1) >= rank(phi(g) - 1) - |G|^2 eps n >= (c - eps - |G|^2 eps) n >= (c - eps - |G|^2 eps) dim W`

as soon as `eps` is so small that `c - eps - |G|^2 eps > 0`. Also `W != 0` for small `eps`.

- If `K` has characteristic `2`, take `G` of order `2`. Then `(rho(g) - 1)^2 = 0`, so `rank(rho(g) - 1) <= (dim W)/2`. This is a contradiction for small `eps`.
- Otherwise take `G = (Z/2)^k`. Then `W` has a basis of common eigenvectors, each with a character `G -> {1, -1}`, and a character takes the value `-1` at most `2^(k-1)` times. So the sum of `rank(rho(g) - 1)` over `g != 1` is at most `2^(k-1) dim W`, and some `g != 1` has `rank(rho(g) - 1) <= (2^(k-1)/(2^k - 1)) dim W`.
  Since `2^(k-1)/(2^k - 1)` tends to `1/2`, this is a contradiction for large `k` and then small `eps`. QED

---
rg: 2
id: imitation-by-matrices-is-perfect-or-guessing-proof
kind: route
title: Two proofs of part 1. With finite matrices, cut the matrix of all quotients along its spectrum, which gives an almost honest representation that sees every element the imitation moves. With limits, compare an imitation of the lamplighter group with its weak limit along random far elements
target: imitation-by-matrices-is-perfect-or-guessing
requires:
  - powers-amplify-the-error-of-matrix-imitation
  - fixed-quality-suffices-for-lamplighter-groups
  - matrix-scores-fit-a-group-iff-hyperlinear
---
We write [L] for the proof of `fixed-quality-suffices-for-lamplighter-groups` and [P] for the proof of `powers-amplify-the-error-of-matrix-imitation`.

*Guessing.* In the limit of large sizes independent random unitary matrices `w_x`, their products `w_y w_z` (also for `y = z`) and their inverses have trace 0, and so has `w_(yz)* w_y w_z`. So `tr(u_y* u_z)` tends to `t`, and `||u_y u_z - u_(yz)||_2^2` to at most `2(1 - t)`. This is the line `t + D^2/2 = 1`.

## Part 1, first proof (finite matrices only)

This proof builds good models of `G` directly from imitations of the powers. It uses finite sums and finite matrices, no limit objects.

Suppose that all `G^n` are imitated with errors `(D, t)`, and that `t + D^2/2 < 1`. Let `delta = 1 - D^2/2`, so `delta > t`. If `G` is trivial, there is nothing to prove. Otherwise `t >= 0`, by the definition. We write `tr` for the normalized trace of `d x d` matrices.

**0. What has to be built.** `G` is hyperlinear if there is one number `kappa > 0` such that for every finite `F` in `G` and every `eps > 0` there are unitary matrices `rho(g)`, for `g` in `F` and for the products `g` of two elements of `F`, with `||rho(g)rho(h) - rho(gh)||_2 <= eps` for `g, h` in `F` and `||rho(g) - rho(h)||_2 >= kappa` for different `g, h` in `F`. (Add an identity block of the same size, then take tensor powers of `rho` with its conjugate.) Here `kappa` will depend only on `delta - t`.

**1. The matrix.** Let `E` be a finite subset of `G` with 1 in `E`, `q = |E|`, `N >= 1` and `W = E^N`, a finite subset of `G^N`. Let `u` be an imitation of `G^N` by `d x d` matrices on the finite set of 1 and all elements of `W`, `W^(-1)` and `W^(-1) W`, with errors `D + 1/N` and `t + 1/N`. Let `U` be the block matrix with rows `x` and columns `z` in `W` and with the blocks `U_(xz) = u(x^(-1) z) / |W|`. So `||U|| <= 1`.

For a coordinate `k` and `a, b` in `E` let `(X_(ab) f)(x) = q f(x with x_k := b)` if `x_k = a`, and 0 otherwise. Let `M_a = X_(aa)`. So `X_(ab)* = X_(ba)` and `||X_(ab)|| = q`. Further `X_(ab) = S_a* S_b`, where `(S_a f)(x) = f(x with x_k := a)`.

*(A) Translation, exact.* If `h, h', gh, gh'` are in `E`, then `M_(gh) U X_(gh',h') = X_(gh,h) U M_(h')`, and the same holds for `U*`. For `U`, both sides have the blocks `q^2 u(x^(-1) z') / |W|` with the entry `h^(-1) h'` in coordinate `k`.

*(B) One coordinate is not felt.* The mean over `k` of `||U* M_a U - U* U||_2^2` is at most `q/N`, where `||Y||_2^2` is the sum of the squares of all entries, divided by `d`; the same holds for `U M_a U* - U U*`. The `N` functions `x -> q 1(x_k = a) - 1` on `W` are orthogonal with mean square `q - 1`. The block `(z,w)` of the difference is `1/|W|` times the mean over `x` of such a function times `u(x^(-1)z)* u(x^(-1)w)`. Use Bessel's inequality.

From now on we take the direct sum over all `k`. So the size is multiplied by `N`, and `||Y||_2^2` is the sum of the squares of all entries divided by `dN`. In particular `||U||_2 = 1`, and by (B) `||U* M_a U - U* U||_2 <= (q/N)^(1/2)`.

*The cut.* Let `A = U* U`. So `0 <= A <= 1`, and its eigenvalues `s_i^2`, `s_i >= 0`, have the sum `dN`. Let `0 < r_0 < 1` and let `L >= 1` be an integer. At most `r_0^(-2) dN` of the `s_i` are above `r_0`. So one of the `L` disjoint intervals `(r_0 + (j-1)r_0/L, r_0 + j r_0/L]`, `j = 1, ..., L`, contains at most `dN/(L r_0^2)` of them. Let `r` be its upper end and `e = r_0/L`. So

(1) `r_0 < r <= 2 r_0`, and at most `dN/(L r_0^2)` of the `s_i` are in `(r - e, r]`.

Let `P` be the spectral projection of `A` for the `s_i > r`, and `A^-` the inverse of `A` on the range of `P`, 0 on the complement. So `P` has rank at most `r_0^(-2) dN`, `||A^-|| <= r_0^(-2)`, and `P = A A^- = U* U A^-`.

*Two kinds of small.* `Y ~ Y'` means `||Y - Y'||_2 <= C N^(-1/2)`, where `C` depends only on `q` and `r_0`, not on `N`, `u`, `L` or `r`. `Y =~ Y'` means `||Y - Y'||_2^2 <= C'/N + C/L`, where `C` depends only on `q` and `r_0`, and `C'` only on `q`, `r_0` and `L`. As all matrices below have norms bounded in terms of `q` and `r_0`, both relations may be multiplied by them from both sides. Both may be added, a fixed number of times, and both pass to adjoints; and `~` implies `=~`. By (B), `U* M_a U ~ U* U` and `U M_a U* ~ U U*`.

**2. An almost honest representation.** For fixed `g` write `X^h = X_(gh,h)`, for `h` with `h, gh` in `E`.

1. `U M_a P ~ U P`, as `P = U* U A^-`. So `P M_a P ~ P`, as `P = A^- U* U`.
2. `A X^(h') P ~ U* X^h U P`: multiply (A) by `U*` and `P`, and use (B) and 1.
3. `U U* X^(h') U P ~ U X^h A P`: the same with (A) for `U*`, multiplied by `U` and `U P`.
4. By 2 and 3, for all `h', h''`

   (2) `U (A X^(h') - X^(h'') A) P ~ 0`.

   Multiply by `A^- U*`: `P(A X^(h') - X^(h'') A)P ~ 0`. With `h' = h''` this says that `P X^h P` commutes with `A` up to a small error. So then, for all `h', h''`, `A (P X^(h') P - P X^(h'') P) ~ 0`, and `P X^(h') P ~ P X^(h'') P`. For `g` in `E` let `rho(g) = P X_(g,1) P`.
5. If `g', gg'` are in `E`, then `P X_(gg',g') A X_(g',1) P ~ P A X_(gg',1) P`. Insert `M_(g')` between `U*` and `U`. By (A), `M_(g') U X_(g',1) = X_(g',1) U M_1`, and in the same way `X_(gg',g') U* X_(g',1) = M_(gg') U* X_(gg',1)`. So the left side is, up to a small error, `P M_(gg') U* X_(gg',1) U M_1 P`. Use 1 twice, then 2.
6. *Nothing crosses the cut:* `(1 - P) A X_(g,1) P =~ 0`. Use a basis of eigenvectors of `A`, and let `x_(ij)` be the entries of `X_(g,1)`. By (2) with `h' = h'' = 1`, the matrix with the entries `s_i (s_i^2 - s_j^2) x_(ij)`, `s_j > r`, is `~ 0`. (Here it is important to use (2) and not the formula after it, which says nothing about the rows with `s_i <= r`.) In the rows with `s_i <= r - e` we have `s_j^2 - s_i^2 >= r^2 - (r-e)^2 >= r e` and `s_i^2 <= r s_i`. So there `|s_i^2 x_(ij)| <= e^(-1) |s_i (s_i^2 - s_j^2) x_(ij)|`, and these rows contribute at most `C'/N` to the squared norm. By (1) there are at most `dN/(L r_0^2)` rows with `r - e < s_i <= r`. In each of them the sum of the squares `|s_i^2 x_(ij)|^2` is at most `r^4 q^2 <= 16 r_0^4 q^2`. So they contribute at most `16 q^2 r_0^2 / L`.
7. If `g, g', gg'` are in `E`, then `rho(g) rho(g') =~ rho(gg')`. By 6 we may put a `P` in front of `A X_(g',1) P` in 5, and by 4 move `A` to the right on both sides: `P X_(gg',g') P X_(g',1) P A =~ P X_(gg',1) P A`. Multiply by `A^-`, and use `P X_(gg',g') P ~ rho(g)` from 4. In the same way, `rho(g)* rho(g) = P X_(1,g) P X_(g,1) P =~ P M_1 P ~ P` for every `g` in `E`: this is 5 for the pair `g^(-1), g`, where only `g` and 1 must be in `E`.

On the range of `P` let `rho(g) = w(g) |rho(g)|` with `w(g)` unitary. As `|y - 1| <= |y^2 - 1|` for real `y >= 0`, `||rho(g) - w(g)||_2 <= ||rho(g)* rho(g) - P||_2`. So we may replace `rho(g)` by the unitary `w(g)`.

**3. If `rho(c)` is near `P`, then `c` moves nothing.** Let `c` in `E` be different from 1. Let `v` be the direct sum, over all `k`, of `N` copies of the column with the blocks `v_x = u(x^(-1)) / |W|^(1/2)`. So `v* v = 1`. Let `<Y, Z> = Tr(Y* Z)/(dN)`, with the sum `Tr` of the diagonal entries. Then `||v v*||_2 = 1`, so for every `Y`

(3) `|<v, Y v>| = |Tr(Y v v*)|/(dN) <= ||Y||_2`, and `|<U* v, Y U* v>| = |<v, U Y U* v>| <= ||Y||_2`.

So these numbers are small if `Y` is. The row `v* U` has the blocks `B(z) / |W|^(1/2)`, where `B(z)` is the mean over `x` of `u(x^(-1))* u(x^(-1) z)`. Let `T` be the mean over `k` and `z` of `||B(z with z_k := c) - B(z with z_k := 1)||_2^2`. Then

`T = ||(S_c - S_1) U* v||_2^2`.

*For large `N`, `T <= 4 ||rho(c) - P||_2 + 33 r_0^2`.* Write `U* v = P U* v + (1-P) U* v`. So `T` is at most twice the sum of the squares for the two parts.

- For `a = c` and `a = 1`: `||S_a (1-P) U* v||_2^2 = <v, U (1-P) M_a (1-P) U* v>` is, up to a small error, `<v, U (1-P) U* v>`, because `U (1-P) M_a (1-P) U* ~ U (1-P) U*` by 1 and (B), and by (3). This is at most `||(1-P) A|| <= r^2 <= 4 r_0^2`. So the second part contributes at most `2 (2 * 4 r_0^2 + 2 * 4 r_0^2) = 32 r_0^2`, up to a small error.
- `||(S_c - S_1) P U* v||_2^2 = <U* v, P (M_c + M_1 - X_(c,1) - X_(1,c)) P U* v>` is, up to a small error, `2 Re <U* v, (P - rho(c)) U* v>`, by 1, and this is at most `2 ||rho(c) - P||_2` by (3). So the first part contributes at most `4 ||rho(c) - P||_2`, up to a small error.

**4. But something moves.** Let `delta_N = 1 - (D + 1/N)^2/2` and `t_N = t + 1/N`, and let `N` be so large that `t_N <= 1`. `Av[...]` is the mean over `z` in `W`. For `z` in `W` and `z_k = 1` let `c_k z` be `z` with `z_k := c`. Let `a(z) = q |{k : z_k = 1}| / N`, a function with mean 1 and values at most `q`. Let

`V(z) = (q/N) sum_k u(c_k z)` and `B'(z) = (q/N) sum_k B(c_k z)`, sums over the `k` with `z_k = 1`.

- *Sums over different elements are short.* The elements `c_k z` are different for different `k`. So `||V(z)||_2^2 <= t_N a(z)^2 + q^2/N`, and `||V(z)||_2 <= t_N^(1/2) a(z) + q N^(-1/2)`. The same holds for `B'(z)`, which is the mean over `x` of the unitary `u(x^(-1))*` times `(q/N) sum_k u(x^(-1) c_k z)`.
- *`B(c_k z)` is close to `B(z)`.* If `z` is uniform in `W`, then `z` with `z_k := 1` is uniform among the points with `z_k = 1`. So `Av[(q/N) sum_k ||B(c_k z) - B(z)||_2] <= T^(1/2)`, the sum over `z_k = 1`, by the inequality of Cauchy and Schwarz. In particular `Av[||B'(z) - a(z)B(z)||_2] <= T^(1/2)`.
- *The product rule* for `x^(-1)` and `c_k z` gives `delta_N <= Re tr(u(c_k z)* B(c_k z))`.

Take the mean of the last inequality over `z` and `k` with the weights `q/N` for `z_k = 1`; they have the sum `a(z)`, and `Av[a(z)] = 1`. Replace `B(c_k z)` by `B(z)`. As `||B(z)||_2 <= 1`,

`delta_N <= Av[Re tr(V(z)* B(z))] + T^(1/2) <= t_N^(1/2) Av[a(z) ||B(z)||_2] + q N^(-1/2) + T^(1/2)`,

and `Av[a(z) ||B(z)||_2] <= Av[||B'(z)||_2] + T^(1/2) <= t_N^(1/2) + q N^(-1/2) + T^(1/2)`. As `t_N <= 1`, together

(4) `delta_N <= t_N + 2 T^(1/2) + 2 q N^(-1/2)`.

**5. The end.** Let `r_0 = (delta - t)/26`. By (4), `T >= (delta - t)^2/4`, up to an error that is small for large `N`. By 3, `||rho(c) - P||_2 >= (delta - t)^2/16 - (33/4) r_0^2`, up to small errors. As `r_0^2 < (delta - t)^2/660`, for large `L` and `N`

`||rho(c) - P||_2 >= (delta - t)^2 / 20` for all `c` in `E` other than 1.

Now let `F` be a finite subset of `G` and `eps > 0`. Let `E` consist of 1, the elements of `F` and `F^(-1)`, and the products of two of these. Then choose `L` large, and after that `N` large. For different `g, h` in `F` let `c = g^(-1) h`, an element of `E` other than 1. By 7 for the pair `g, c`, `w(h) =~ w(g) w(c)`. As `w(g)` is unitary, `||w(g) - w(h)||_2` is, up to a small error, `||P - w(c)||_2`, and so `||P - rho(c)||_2`. So the unitary matrices `w(g)`, together with an identity block of size `dN`, are as required in 0. Their size is at most `(1 + r_0^(-2)) dN` and at least `dN`. So, in the norm normalized by the size, the errors in the product rule are at most `eps`, and different elements of `F` have distance at least `kappa = (delta - t)^2 / (40 (1 + r_0^(-2))^(1/2))`. This proves part 1.

## Part 1, second proof (points at infinity)

This was the first proof on this page. It is independent of the one above, and its sections and formulas are numbered anew; other pages cite them by these numbers.

Suppose that all `G^n` are imitated with errors `(D, t)`, that `t + D^2/2 < 1`, and that `G` is not hyperlinear. We derive a contradiction. Let `delta = 1 - D^2/2`, so `delta > t >= 0`.

**1. An imitation of the lamplighter group.** Let `K` be the direct sum of copies `G_k` of `G`, `k` in `Z`, and `Gamma = G wr Z` the group generated by `K` and `s`, `s g_k s^(-1) = g_(k+1)`. Steps 1 to 3 of part 1 in [P] turn imitations of the `G^n` into a map `u: Gamma -> U(R)`, where `R` is a good algebra (an iterated tracial ultraproduct of matrix algebras, with trace `tau`). There both errors are at most the same number `c`; but products are only compared with products and traces with traces, so the two errors can be kept apart. So for all `a, b` in `Gamma`

(1) `||u(a)u(b) - u(ab)||_2 <= D`, that is, `Re tau(u(ab)* u(a)u(b)) >= delta`; and `|tau(u(a)* u(b))| <= t` if `a` and `b` are different.

Let `M` be the von Neumann algebra generated by all `u(a)`. Its predual is separable.

**2. The elements that no honest representation sees.** Call a finite von Neumann algebra with a faithful normal trace *embeddable* if it embeds, with its trace, in a tracial ultraproduct of matrix algebras. Let `N` be the set of all `c` in `G` with `rho(c) = 1` for every homomorphism `rho` from `G` to the unitary group of an embeddable algebra. *`N` is not `{1}`.* Otherwise choose for every `c` in `G` other than 1 such a `rho_c` with `rho_c(c)` not 1. Let `rho` be the direct sum of the trivial representation and all `rho_c`, with positive weights of sum 1 for the traces. If `|tau(rho(c))| = 1`, then `rho(c)` is a scalar, because of the trivial part it is 1, and `rho_c(c) = 1`, a contradiction. So `|tau(rho(c))| < 1` for all `c` not 1, the tensor powers of `rho` are homomorphisms whose traces at these `c` tend to 0, and `G` is hyperlinear, which we excluded.

Let `N_inf` be the direct sum of the copies of `N` in all `G_k`, an infinite subgroup of `K`. Every homomorphism from `Gamma` to the unitary group of an embeddable algebra is trivial on `N_inf`.

**3. Points at infinity.** We use the following from [L], sections 0 to 3; nothing there needs a small `D`.

- `X` is the product of copies of `G` over `Z` with a product measure `mu` of full support, on which `Gamma` acts; `s` preserves `mu`, and the other elements preserve its null sets. For `x` in `X` and an interval `I`, `x_I` in `K` has the coordinates `x_k` for `k` in `I` and 1 elsewhere. `I(n,i) = [-2n-i, 2n-i]`, `1 <= i <= n`, and `g(n,i,x) = s^i (x_(I(n,i)))^(-1)`.
- A subsequence of the averages `(1/n) sum_i u(g(n,i,x)a)* u(g(n,i,x)b)` converges, weak-* in `L^infinity(X) (x) M`, for all `a, b`, to `K_x(a,b)`, with `||K_x(a,b)|| <= 1`, `K_x(a,a) = 1`, `K_(cx)(ca,cb) = K_x(a,b)` for `c` in `Gamma`, and with positive matrices `(K_x(a_i,a_j))`.
- There are right `M`-modules `H_x`, isometries `V_a^x: L^2(M) -> H_x` with `V_a^x* V_b^x = K_x(a,b)`, whose ranges span `H_x`, and isomorphisms `theta_c: H_x -> H_(cx)` with `theta_c V_a^x = V_(ca)^(cx)` and `theta_c theta_d = theta_(cd)`. `N(H)` is the algebra of right `M`-linear bounded maps of `H`, with its trace `Tr`; `||Y||_2^2 = Tr(Y*Y)` and `<Y, Z> = Tr(Y*Z)` for `Y, Z` in `Hom(H_y, H_x)`. All `L^2(H_y, H_x)` lie in one separable Hilbert space, and everything is measurable.
- *Mixing lemma.* If `Phi(x;w)` in `L^2(H_x,H_x)`, `x` in `X`, `w` in `X^m`, has bounded 2-norm, is measurable, and `Phi(sx;sw) = theta_s Phi(x;w) theta_s*` almost everywhere, then it does not depend on `w`. ([L] has `m = 1, 2`; the proof is the same for all `m`.)

From (1), for almost all `x`:

(2) `Re tau(u(a^(-1)b)* K_x(a,b)) >= delta` for all `a, b`, and `Re tau(K_x(a,b)) <= t` for different `a, b`.

Indeed `Re tau(u(gb)* u(ga) u(a^(-1)b)) >= delta` for every `g`, and `|tau(u(ga)* u(gb))| <= t`.

**4. The limit along far elements.** For `z` in `X` let `b(n,i,z) = g(n,i,z)^(-1) = z_(I(n,i)) s^(-i)`. If `c` is in `K` and `n` is large, then `c b(n,i,z) = b(n,i,cz)`; and `s b(n,i,z) = b(n,i-1,sz)` for `i > 1`, as `I(n,i) + 1 = I(n,i-1)`. So multiplying by `s` changes the averages over `i` below only by the terms at the two ends, at most `2/n`. For `x, y` in `X` and `a` in `Gamma` let `W_a^(xy) = V_a^x V_a^y*`, a partial isometry in `Hom(H_y,H_x)` with 2-norm 1, so `theta_c W_a^(xy) theta_c* = W_(ca)^(cx,cy)`. The averages `(1/n) sum_i W_(b(n,i,z))^(xy)` are contractions with 2-norm at most 1. For a subsequence of `n` they converge, as bounded functions of `(x,y,z)` with values in a separable Hilbert space, in the weak-* topology (that is, tested against integrable functions), to a function `F_(xyz)`, again contractions with 2-norm at most 1. So almost everywhere

(3) `theta_c F_(xyz) theta_c* = F_(cx,cy,cz)` for all `c` in `Gamma`, and `F_(yxz) = F_(xyz)*`.

*`F` does not depend on `z`.* By the mixing lemma `F_(xyz) F_(yxz')` is a function `C_x` of `x` alone, that is, `F_(xyz) F_(xyz')* = C_x`. So for almost all `x, y, z, z''`: `(F_(xyz) - F_(xyz'')) F_(xyz')* = 0` for almost all `z'`. The set of `Y` in `L^2(H_y,H_x)` with `(F_(xyz) - F_(xyz'')) Y* = 0` is closed. So it contains the essential range of the function `z' -> F_(xyz')`, and for almost all `z, z''` it contains `F_(xyz)` and `F_(xyz'')`. So `(F_(xyz) - F_(xyz''))(F_(xyz) - F_(xyz''))* = 0`. We write `F_(xy)`.

**5. The limit does not see `N_inf`.** We show for all `c` in `N_inf` and almost all `x, y`

(4) `theta_c F_(c^(-1)x, y) = F_(xy)`.

By the mixing lemma `F_(xy) F_(xy)* = A_x`, a function of `x` alone, `0 <= A_x <= 1`, `Tr A_x = ||F_(xy)||_2^2 <= 1`, `theta_c A_x theta_c* = A_(cx)`. As `F_(yx) = F_(xy)*`, also `F_(xy)* F_(xy) = A_y`. Let `F_(xy) = A_x^(1/2) J_(xy)` be the polar decomposition, so `J_(xy)` is a partial isometry from the support of `A_y` onto the support of `A_x`, `J_(xy) A_y = A_x J_(xy)` and `J_(yx) = J_(xy)*`. Let `r > 0`, let `P_x` be the spectral projection of `A_x` for `(r, 1]`, so `Tr P_x <= 1/r`, and `J^r_(xy) = P_x J_(xy) = J_(xy) P_y`. These are unitary maps from `P_y H_y` to `P_x H_x` with 2-norm at most `r^(-1/2)`, `J^r_(yx) = J^r_(xy)*`, and `theta_c J^r_(xy) theta_c* = J^r_(cx,cy)`.

This is the situation in [L], section 3, after the first use of the lemma. We repeat the argument. By the mixing lemma `J^r_(xy) J^r_(yz) J^r_(zx) = psi_x` depends on `x` alone. So `J^r_(xy) J^r_(yz) = psi_x J^r_(xz)` with `psi_x` unitary on `P_x H_x` and `theta_c psi_x theta_c* = psi_(cx)`. Taking adjoints, and comparing with the same rule for `(z,y,x)`, `psi_x J^r_(xz) = J^r_(xz) psi_z*`. So `psi_x* J^r_(xz) = J^r_(xz) psi_z`, and

`psi_x psi_x J^r_(xz) = psi_x J^r_(xy) J^r_(yz) = J^r_(xy) psi_y* J^r_(yz) = J^r_(xy) J^r_(yz) psi_z = psi_x J^r_(xz) psi_z`.

So `psi_x J^r_(xz) = J^r_(xz) psi_z`, hence `psi_z = psi_z*` and `psi_z^2 = P_z`. Put `J'_(xy) = psi_x J^r_(xy) = J^r_(xy) psi_y`. Then `J'_(xy) J'_(yz) = psi_x J^r_(xy) J^r_(yz) psi_z = psi_x psi_x J^r_(xz) psi_z = J'_(xz)`, and `J'_(yx) = J'_(xy)*`, `theta_c J'_(xy) theta_c* = J'_(cx,cy)`. (In [L] the part where `psi = -1` was cut away. This is not necessary.)

As in [L], section 4, let `L` be the module of the measurable families `zeta_x` in `P_x H_x` with `zeta_x = J'_(xy) zeta_y` for almost all `x, y`, isomorphic to `P_x H_x` by evaluation at almost every `x`, and let `(pi(c) zeta)_x = theta_c zeta_(c^(-1)x)`. This is a homomorphism from `Gamma` to the unitary group of `N(L)`. `N(L)` is a corner of `M (x) B(l^2)` by a projection `p` of trace at most `1/r`. With the normalized trace it is embeddable (or 0): `M` has a separable predual, and the moments of its generators are limits of moments of matrices ([P]), so `M` lies in one tracial ultraproduct `R_0` of matrix algebras. This is a factor, so in `R_0 (x) B(l^2)` the projection `p` is equivalent to one in the `k x k` matrices over `R_0`, if `k >= 1/r`, and this one is the class of a sequence of projections in matrix algebras, as at the end of [L], section 5. By 2, `pi(c) = 1` for `c` in `N_inf`. So for almost all `x, y` and all `zeta` in `L`: `J'_(xy) zeta_y = zeta_x = theta_c zeta_(c^(-1)x) = theta_c J'_(c^(-1)x, y) zeta_y`. As `zeta_y` runs through all of `P_y H_y`, `theta_c J'_(c^(-1)x,y) = J'_(xy)`. As `J^r_(xy) = psi_x J'_(xy)` and `theta_c psi_(c^(-1)x) = psi_x theta_c`, the same holds for `J^r`, and in the same way for `A_x^(1/2) J^r_(xy)`. For `r -> 0` this tends to `F_(xy)`, and (4) follows. Taking adjoints, also `F_(x, c^(-1)y) theta_c* = F_(xy)`.

**6. The estimate.** For `b` in `Gamma` let `B(b)` be the integral of `K_x(1,b)` over `mu`, an element of `M` with norm at most 1. Let `C` be a finite subset of `N_inf` with `m` elements. For `b = b(n,i,z)` we take means over `i = 1, ..., n` and over `z` in `X`, and then the limit over the subsequence of `n`. We write `E` for this limit of means.

*(a) `E ||B(cb) - B(b)||_2^2 = 0` for `c` in `C`.* As `K_x(1,b) = V_1^x* V_b^x`, for `b, b'` in `Gamma`

`tau(B(b)* B(b')) = int int tau(V_b^y* V_1^y V_1^x* V_(b')^x) = int int <W_1^(xy), V_(b')^x V_b^y*> dmu(x) dmu(y)`.

- For `b' = b` the second entry is `W_b^(xy)`. So `E ||B(b)||_2^2 = kappa`, where `kappa = int int <W_1^(xy), F_(xy)>`.
- Replace `b` by `cb`. For large `n`, `c b(n,i,z) = b(n,i,cz)`. The image of `mu` under `c` has a density with respect to `mu`, an integrable function of `z`, and `F` does not depend on `z`. So `E ||B(cb)||_2^2 = kappa`.
- For `b' = cb` the second entry is `theta_c V_b^(c^(-1)x) V_b^y* = theta_c W_b^(c^(-1)x, y)`. After the substitution of `cx` for `x`, which brings in an integrable density, the limit of the means is `int int <W_1^(xy), theta_c F_(c^(-1)x,y)>`. By (4) this is `kappa`.

So `E ||B(cb) - B(b)||_2^2 = kappa + kappa - 2 Re kappa = 0`, as `kappa` is real.

*(b) Averages over `C` are short.* By (1), `||(1/m) sum_(c in C) u(cb)||_2^2 = m^(-2) sum_(c,c') tau(u(cb)* u(c'b)) <= 1/m + t`. By (2), `||(1/m) sum_c V_(cb)^x||_2^2 = m^(-2) sum_(c,c') tau(K_x(cb,c'b)) <= 1/m + t`. As `V_1^x*` is a contraction, `||(1/m) sum_c B(cb)||_2 <= (1/m + t)^(1/2)`.

*(c) The end.* Let `eps > 0`. By (a) there is a `b` with `||B(cb) - B(b)||_2 <= eps` for all `c` in `C`. By (2) with `a = 1`, `delta <= Re tau(u(cb)* B(cb)) <= Re tau(u(cb)* B(b)) + eps` for all `c` in `C`. Take the mean over `C`, and use (b) twice:

`delta <= ||(1/m) sum_c u(cb)||_2 ||B(b)||_2 + eps <= (1/m + t)^(1/2) ((1/m + t)^(1/2) + eps) + eps`.

`m` can be as large and `eps` as small as we like. So `delta <= t`, a contradiction. This proves part 1.

## Parts 2 to 4

**Part 2.** If `G` is hyperlinear, so are its powers. If `sup_n q(G^n) = c < 3^(1/2) - 1`, then all `G^n` are imitated with errors `(c, c)`, and `c + c^2/2 < 1`, so `G` is hyperlinear by part 1. As `q <= 3^(1/2) - 1` for every group, only the two values remain.

**Part 3.** If `G x G` embeds in `G`, then all `G^n` embed in `G` ([P], part 3). So `q(G^n) <= q(G)`, and `q(G) = sup_n q(G^n)`. Brin's group `2V` contains its square ([P], part 3) and is not hyperlinear (`brin-2v-trivial-maps-to-matrix-ideal-quotients`).

**Part 4.** Suppose that for all `n` every finite `S = S^(-1)` in `G^n` that contains 1 has a fit of weight 1 with error at most `e = 9 * 10^(-6)`. This is below `14^(-4) > 2.6 * 10^(-5)`, so part 1 of `matrix-scores-fit-a-group-iff-hyperlinear`, with the constant 13.1 that holds in this range, gives unitary matrices with `u_1 = 1` and both errors at most `13.1 e^(1/4) < 0.72 < 3^(1/2) - 1`. For other finite sets that contain 1 restrict from the union of the set and its inverses. So `q(G^n) <= 0.72` for all `n`, and `G` is hyperlinear by part 2. If `G` contains a copy of `G x G`, move the set to `G` as in [P], part 4. QED

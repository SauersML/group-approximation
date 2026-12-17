---
rg: 2
id: a-deck-mixes-abruptly-when-one-card-relaxes-at-once-proof
kind: route
title: "The square root of the state of one place together with a random half of the others turns a sum of exchanges into an ordinary quadratic form, with no trace of the number of colours"
target: a-full-deck-mixes-abruptly-when-one-card-relaxes-at-once
requires: []
---

**Setting.** `P` is a symmetric `N x N` matrix with entries `>= 0` and row sums 1; `P(x,x) > 0` is allowed. `τ_xy` exchanges the places `x` and `y`. Put

    H_P = sum_{x != y} P(x,y) τ_xy  (ordered pairs),     L_P = sum_{x<y} P(x,y)(1-τ_xy) = (N - tr P)/2 - H_P/2.

`J` is the matrix with all entries `1/N`; `H_M` is defined for every symmetric matrix `M` in the same way. `|M|` is the operator norm, `|w|_2` the Hilbert-Schmidt norm. For a shape `λ` with `N` boxes `k = N - λ_1`, and `λ'` is the transposed shape. All shapes with the same `k` form *layer `k`*. On the shape `λ`

    H_J = (2/N) · (sum of the contents) = (1/N)(sum λ_i² - sum λ'_j²) <= λ_1 - 1.                    (0)

Every irreducible representation of `S_N` occurs in `(C^q)^{⊗N}` with `q = N`, where `τ_xy` exchanges two factors. So bounds there, with constants free of `q`, hold in all representations.

## 1. The main estimate

Let `P` and `Q` be two matrices as in the setting, `E = P - Q`, `|E| <= c`. Let `ψ` be a unit vector in `(C^q)^{⊗N}` and `κ > 0`.

*A random half.* Let `A` contain each place with probability 1/2, independently. For `x` not in `A` let `ρ_x` be the state of `ψ` on `x` and `A`. We read it as an operator on `C^q ⊗ H_A`, the same space for all `x`. Let `v_x = sqrt(ρ_x)`, so `|v_x|_2 = 1`. For `z` in `A` let `T_z` exchange the factor `C^q` with the factor `z`. Put

    S_x = 2 sum_{z in A} E(x,z) T_z,     h(t) = min(1, |t|/κ),     h_x = h(S_x),     w_x = sum_{y not in A} Q(x,y) v_y.

`S_x` and `h_x` are self-adjoint, and `h(t)² <= t²/κ²` gives `|h_x w|_2 <= |S_x w|_2/κ` for every `w`.

**Proposition 1.** `|<ψ, H_E ψ>| <= N(κ/4 + 2c) + 4 (N/2)^{1/2} ( 2 𝔼 sum_{x not in A} |h_x w_x|_2 + cN/2 )^{1/2}`.

*Proof.* For `x` not in `A` let `S'_x` be the sum of `E(x,y) τ_xy` over `y != x` not in `A`. A pair lies outside `A` with probability 1/4. So `<ψ,H_E ψ> = 4 𝔼 sum_{x not in A} <ψ,S'_x ψ>`, and we split

    <ψ,S'_x ψ> = <(1-h_x)ψ, S'_x ψ> + <h_x ψ, S'_x ψ>.

*First part.* On `ψ` the operator `S_x` is `2 sum_{z in A} E(x,z) τ_xz`. So `2S'_x ψ - S_x ψ = 2 sum_{y != x} ±E(x,y) τ_xy ψ`, with independent fair signs, because `ψ` is fixed before `A` is drawn. The mean square of its norm is at most `4 (E²)(x,x) <= 4c²`. Since `|t(1-h(t))| <= κ/4`, the mean of `|<(1-h_x)ψ,S'_xψ>|` is at most `(κ/4 + 2c)/2` for given `x` outside `A`. Sum over `x` and multiply by 4: at most `N(κ/4 + 2c)`.

*Second part.* Read `ψ` as an operator from the space of all places other than `x` and `A` to `C^q ⊗ H_A`. It is `v_x U` with a partial isometry `U`. The vector `τ_xy ψ` has on `x` and `A` the state that `ψ` has on `y` and `A`, so it is `v_y U'`. By Hölder's inequality with the exponents 4, 2, 4,

    |<h_x ψ, τ_xy ψ>| <= |v_x h_x v_y|_1 = |v_x^{1/2} · v_x^{1/2} h_x v_y^{1/2} · v_y^{1/2}|_1
                      <= ( tr h_x v_x h_x v_y )^{1/2} = <u_x,v_y>^{1/2},      u_x = h_x v_x h_x,  |u_x|_2 <= 1.

`<u_x,v_y> >= 0`, as both are positive operators. Entry by entry `|E| <= P + Q = 2Q + E`. By the Cauchy-Schwarz inequality, with sums over `x,y` not in `A`,

    𝔼 sum |E(x,y)| <u_x,v_y>^{1/2}  <=  ( 𝔼 sum_{x != y} |E(x,y)| )^{1/2} ( 𝔼 sum (2Q+E)(x,y) <u_x,v_y> )^{1/2}.

The first mean is at most `N/2`. In the second one the part with `E` is at most `c (sum|u_x|_2²)^{1/2} (sum|v_y|_2²)^{1/2}`, in the mean at most `cN/2`. The part with `Q` is `2 sum_x <u_x,w_x>`, and `<u_x,w_x> = tr(v_x · h_x w_x h_x) <= |h_x w_x|_2`. ∎

We also use: for a fixed Hilbert-Schmidt operator `w` on `C^q ⊗ H_A`,

    sum_{x not in A} |S_x w|_2²  <=  4c² sum_{z in A} |T_z w|_2²  =  4c² |A| |w|_2².                 (1)

This is the bound `|E| <= c`, applied to the field `z -> T_z w` on `A`.

## 2. Theorem 1

Let all eigenvalues of `P` except one eigenvalue 1 lie in `[-c,c]`, and `Q = J`, so `|E| <= c`. Then `w_x = w = (1/N) sum_{y not in A} v_y` does not depend on `x`. With `n = N - |A|` we have `|w|_2 <= n/N`. By (1)

    sum_{x not in A} |h_x w|_2 <= (1/κ) sqrt(n) · 2c sqrt(|A|) · n/N <= cn/κ,     in the mean  <= cN/(2κ).

Proposition 1 gives

    |H_P - H_J| <= N ( κ/4 + 2c + 2 sqrt(c) (1 + 2/κ)^{1/2} ).                                      (2)

For `c = 0` there is nothing to prove, as then `P = J`. Otherwise take `κ = (32c)^{1/3}` and `y = c^{1/3}`. The bracket is `y (0.794 + 2y² + 2(0.63 + y)^{1/2})`, which is below `3y` for `c <= 1/30`. As `|tr P - tr J| <= cN`, also `|L_P - L_J| <= (3c^{1/3} + c)N/2 <= 2c^{1/3} N`. ∎

**Energy.** By (0), if `c <= 1/30`, then on every shape

    L_P >= ( N - 1 - cN - (λ_1 - 1) - 3c^{1/3} N )/2 = k/2 - (3c^{1/3} + c) N/2.                     (3)

## 3. Few cards

**(B)** If all eigenvalues of `P` except one eigenvalue 1 are at most `c`, `c >= 0`, then `L_P >= k(1 - k/N - 2c)` on layer `k`. Nothing is asked about negative eigenvalues. This is due to G. Alon (arXiv:2610.22151, Lemmas 5.3 and 5.4, as reported to us). *Proof.* Layer `k` occurs in the functions `f(x_1,...,x_k)` of `k` different places whose sum over the free places of each card is 0. In `<f,L_P f>` drop the exchanges of two of the `k` cards; they are `>= 0`. What is left is the sum over `X = (x_1,...,x_k)` of `f(X)² (k - <1_X,P1_X>)`, minus the sum over the cards `i` and the places of the others of `sum_{x != y} P(x,y)h(x)h(y)`. Here `h` is `f` as a function of the place of card `i`, and 0 on the places of the others. The sum of `h` is 0 and `P(x,x) >= 0`, so the last sum is at most `c|h|²`, together at most `ck|f|²`. And `<1_X,P1_X> <= k²/N + ck`. ∎

## 4. Theorem 2

*Upper half.* Let `h_T` be the density of the deck at time `T`. Then `|h_T - 1|_2² = sum_λ f^λ tr exp(-2T L_P|_λ)`, without the trivial shape. For layer `k` the sum of `(f^λ)²` is at most `binom(N,k)² k! <= (eN²/k)^k`. Let `c <= 1/15625`, so `y = c^{1/3} <= 1/25`, and `T = log N + u`, `u = 25y log N + v`, `v >= 7`.

* `k <= N/4`. By (B) the logarithm of the contribution of layer `k` is at most `k` times

      1 - log k + 2(k/N) log N + 4c log N - 2u(3/4 - 2c).

  `-log k + 2(k/N)log N` is convex in `k`, and at both ends at most `1.1`. So this is at most `2.4 - v/2`.
* `k > N/4`. By (3), with `(3y + c)/2 <= 1.51y` and `N < 4k`, it is at most `k` times

      1 + 2 log N - log k - (log N + u) + 12.1 y (log N + u)  <=  2.4 + 12.1 y log N - u/2  <=  2.4 - v/2.

The sum over `k >= 1` is at most `2 exp(2.4 - v/2) <= 23 e^{-v/2}`.

*Lower half.* Let `t = log N - v >= 0`, and let `p` be the largest entry of `P`. A place `x` has no exchange until `t` with probability `exp(-t(1-P(x,x))) >= e^{-t}`. So the number `U` of such places has mean at least `e^v`. For `x != y` the covariance is `exp(-t(2-P(x,x)-P(y,y))) (e^{tP(x,y)} - 1) <= e^{-2t} N^{3p} t P(x,y)`. Together these are at most `e^{2v} N^{-1+3p} log N`. By Chebyshev's inequality `U < e^v/2` has probability at most `4e^{-v} + 4N^{-1+3p} log N`. All these places still have their first card. A uniform deck has in the mean one card at its first place, so at least `e^v/2` of them with probability at most `2e^{-v}`. The distance is therefore at least `1 - 6e^{-v} - 4N^{-1+3p} log N`. Here `p <= c + 1/N`. ∎

## 5. Theorem 3: only the gap

From here on only an upper bound is known: *all eigenvalues of `P` except one eigenvalue 1 are at most `c`,* where `c >= 0`. Testing with `1_x - 1/N` and `1_x + 1_y - 2/N` gives `p <= c + 2/N`. Also `tr P <= 1 + cN`.

**Theorem 4.** For every `ε > 0` there are `c_0 > 0` and `N_0` such that `H_P <= λ_1 + εN` on every shape `λ`, whenever `c <= c_0` and `N >= N_0`.

*Theorem 4 gives Theorem 3.* On every shape `L_P >= (N - 1 - cN - λ_1 - εN)/2 = k/2 - (ε + c)N/2 - 1/2`. Let `T = (1+δ) log N`. For `k <= N/4` the first bound in section 4 holds with `u = δ log N`, as it used (B) only. For `k > N/4` the logarithm of the contribution is at most `k(2.4 - δ log N) + (1+δ)((ε + c)N + 1) log N`. Both sums tend to 0 when `ε + c` is small against `δ`. The lower half is that of section 4 with `v = δ log N`. ∎

The rest is the proof of Theorem 4. The idea: only a bounded number of eigenvalues of `P` lie far below 0. So `P` is close in norm to a matrix `Q` that is constant on a bounded number of blocks. Proposition 1 compares `P` with `Q`, and for `Q` one can compute.

**Lemma 2 (few very negative eigenvalues).** Let `f_1,...,f_j` be orthonormal eigenvectors of `P` with eigenvalues at most `-β < 0`. Then `β² j <= 1 + cj`.

That only few eigenvalues can lie far below 0 is Theorem 1.7 of Buhai, Hua, Steurer and Vári-Kakas ([arXiv:2508.02825](https://arxiv.org/abs/2508.02825), 2025), in greater generality. In our case, with one eigenvalue above `c`, it gives `j <= ((1-c)/(β²-c))²` for `β² > c`. The bound `1/(β²-c)` used here is smaller if `β² - c < (1-c)²`, so for all `β` not close to 1. The main idea of the proof below is theirs too: the entrywise square of a Gram matrix, here divided by the lengths of the vectors.

*Proof.* Let `Φ_x = (f_1(x),...,f_j(x))`, `W_x = Φ_x Φ_x^T/|Φ_x|`, and `W_x = 0` if `Φ_x = 0`. So `|W_x|_2 = |Φ_x|` and `sum_x |Φ_x|² = j`. By the Cauchy-Schwarz inequality

    sum P(x,y) <W_x,W_y> = sum P(x,y) <Φ_x,Φ_y>²/(|Φ_x||Φ_y|)
                         >= ( sum P(x,y) |<Φ_x,Φ_y>| )² / sum P(x,y)|Φ_x||Φ_y|  >=  (βj)²/j = β² j.

On the other hand the left side is at most `(1/N)|sum_x W_x|_2² + cj`. As `2/(ab) <= 1/a² + 1/b²` and `sum_y Φ_yΦ_y^T = 1`,

    |sum_x W_x|_2² = sum_{x,y} <Φ_x,Φ_y>²/(|Φ_x||Φ_y|) <= sum_x |Φ_x|^{-2} sum_y <Φ_x,Φ_y>² <= N. ∎

*Choice of the constants.* Fix `0 < β < 1`, and let `c <= β²/2`. Let `θ_1 <= ... <= θ_K` be the eigenvalues of `P` below `-β`, with orthonormal eigenvectors `f_1,...,f_K`. By Lemma 2 `K <= 2/β²` and `θ_i² <= 1/i + c`. With `θ_0 = 1`, `f_0 = N^{-1/2}`,

    P^K = sum_{i=0}^K θ_i f_i f_i^T,    |P - P^K| <= β,    sum_{i=0}^K θ_i² <= G := 3 + log(2/β²).     (4)

**Lemma 3 (blocks).** There are `M` and `η > 0`, depending on `β` only, such that for all `c` below a bound depending on `β` the places can be divided into at most `M` classes with at least `ηN` places each, and `|P - Q| <= 3β` for `Q = ΠPΠ`, where `Π` averages over the classes.

*Proof.* Let `F(x) = sqrt(N) (f_1(x),...,f_K(x))` and `g = |F|`. The mean of `g²` is `K`. Let `t(R)` be the mean of `g² 1(g > R)`.

*`t(R)` is small, uniformly in `N`.* Since `|θ_i| >= β`, we have `g <= Pg/β`. Let `R_1 = βR/2`, `a = g1(g > R)`, `b = g1(g > R_1)`, so `a <= b` and `g <= R_1 + b`. Then

    t(R) <= (1/β)( R_1 mean(a) + (1/N)<b,Pb> ) <= (1/β)( R_1 t(R)/R + mean(b)² + c t(R_1) ).

The first term is `t(R)/2`, and `mean(b) <= K/R_1`. So `t(R) <= (2/β)( 4K²/(β²R²) + cK )`. This is as small as we like if first `R` is large and then `c` small.

*Classes.* Cut the ball of radius `R` in `R^K` into `M_0` cells of diameter `β/4`. Places with `|F| <= R` whose cell holds at least `ηN` places form a class for each such cell. The remaining places are at most `M_0 ηN` places with `|F| <= R` and those with `|F| > R`. If they are at least `ηN`, they form a class of their own, otherwise they join the largest class. Compare `F` with the function `F_0` that is the centre of the cell on the classes of cells, and 0 on a remaining class of its own. The mean of `|F - F_0|²` is at most `β²/16 + 2t(R) + 4R²(M_0+1)η <= β²/4`, if `R`, then `η` and `c` are chosen well. As `F_0` is constant on classes, the mean of `|F - ΠF|²` is not larger.

*Norm.* `Π` fixes the constants. So `|(1-Π)P^K| <= (sum_{i>=1} |(1-Π)f_i|²)^{1/2} <= β/2`, and `P^K - ΠP^KΠ = (1-Π)P^K + ΠP^K(1-Π)` has norm at most `β`. With (4) `|P - ΠPΠ| <= β + β + β`. ∎

`Q` is again symmetric with entries `>= 0` and row sums 1. All its eigenvalues except one eigenvalue 1 are at most `c`.

**Step 1: `H_P - H_Q` is small.** Use Proposition 1 with `E = P - Q` and `3β` in place of `c`. By (4) `|Q - P^K| <= 4β`. Write `w_x = w'_x + w''_x`, with `P^K` and `Q - P^K` in place of `Q`. Then `sum_x |w''_x|_2 <= 4βN`. Next

    w'_x = sum_{i=0}^K θ_i sqrt(N) f_i(x) c_i,      c_i = N^{-1/2} sum_{y not in A} f_i(y) v_y,      sum_i |c_i|_2² <= 1

by Bessel's inequality. The `c_i` do not depend on `x`. By (1), (4) and the Cauchy-Schwarz inequality over `x` and `i`

    sum_x |h_x w'_x|_2 <= (1/κ) sum_x sum_i |θ_i| sqrt(N) |f_i(x)| |S_x c_i|_2
                       <= (1/κ) (N sum_i θ_i²)^{1/2} ( 4(3β)² N sum_i |c_i|_2² )^{1/2} <= 6βN sqrt(G)/κ.

With `κ = β^{1/4}` Proposition 1 gives `|H_P - H_Q| <= ε_1(β) N` with `ε_1(β) -> 0` for `β -> 0`.

**Step 2: `H_Q <= λ_1 + cMN + C(M) N^{3/4}` on the shape `λ`.** Let `p = ⌈N^{3/4}⌉`, `r = ⌈N^{1/4}⌉`. (The letter `p` has this meaning only here.) Then `λ_{p+1} <= N/(p+1) <= r`. Let `μ` be the first `p` rows of `λ` and `ν` the rest, whose transposed shape has at most `r` rows. The shape `λ` occurs in the representation induced from `μ ⊗ ν`. So it occurs in the space `V` in which each place is either *even*, with a vector in `C^p`, or *odd*, with a vector in `C^r`, and in which the exchange of two odd places has an extra sign. We write the sign with fermion operators: `V` is the part of `(C^p ⊕ C^r)^{⊗N} ⊗ Λ(C^N)` in which exactly the odd places are occupied, `a_x` empties the place `x`. Then `H_Q` is the sum of three parts.

*(a) Both places even.* The part is `sum_{x != y} Q(x,y) sum_{i,i'} (e_{i'i}^{(x)})^* e_{i'i}^{(y)}` with matrix units of `C^p`. For a positive semidefinite matrix `R` the sum `sum_{x,y} R(x,y) Y_x^* Y_y` is `>= 0`. Now `Q <= J + Q_+`, where `0 <= Q_+ <= c` has rank at most `M`, because `Q - J` maps into the functions that are constant on classes. And `Q(x,x) >= 0`, so the terms `x = y` may be added. With `J` we get `(1/N) sum_{x != y} flip + p`, over the set `X` of even places. The group of `X` acts on the part of `λ` with even places `X` by shapes `σ` inside `λ`, so by (0) the first term is at most `(1/N) sum σ_i² <= λ_1`. A unit vector `g` in place of `N^{-1/2}` gives at most `(sum|g|)² + p <= N + p`, so `Q_+` gives at most `cM(N+p)`.

*(b) One even, one odd.* With `D_x = |i><j| a_x` for `i` even, `j` odd, the part is `2 sum_{i,j} sum_{x != y} Q(x,y) D_x^* D_y`. As before it is at most twice the same sum with `J + Q_+`, terms `x = y` included. For a unit vector `g` let `Y = sum g(x) D_x`. Because of the `a_x` the operators `D_x^*` and `D_y` anticommute for `x != y`. So `Y^*Y <= Y^*Y + YY^* = sum g(x)² (D_x^*D_x + D_xD_x^*)`, and the sum over all `i, j` is at most `p + r`. The part is at most `2(p+r)(1+cM)`.

*(c) Both odd.* The part is `-sum_{x != y} Q(x,y) flip_xy` over odd places, with flips of `C^r`. For classes `a, b` let `Q_ab >= 0` be the value of `Q`, and `n_a, n_b` the numbers of odd places. For `a = b` the sum of the flips is twice a sum of contents of a shape with at most `r` rows, so at least `-2r n_a`. For `a != b` we claim: the sum `Z` of the flips over `x` in `a`, `y` in `b` is at least `-r n_b`. Since `Q_ab n_b <= 1` for all `a, b`, the part is then at most `2rM + rM²`.

*Proof of the claim.* Two matrices `X = (X_jj')` and `Y = (Y_jj')` over `C^r`, with operator entries from two commuting algebras, both positive as operators, satisfy `sum_{jj'} X_jj' Y_jj' >= 0`. For if `X = C^*C` and `Y = D^*D`, the sum is `sum_{kl} (sum_j C_kj D_lj)^* (sum_j C_kj D_lj)`. Now let `X_jj'` be the sum of `e_{j'j}^{(x)}` over the odd `x` in `a`. As an operator `X` is the sum of the flips of one more place 0, with the space `C^r`, with the places in `a`. This is a Jucys-Murphy element. Its eigenvalues are contents of boxes in shapes with at most `r` rows, so `X + r >= 0`. Let `Y_jj'` be the sum of `e_{jj'}^{(y)}` over the odd `y` in `b`. Each term is `|Φ><Φ|` with `Φ = sum_j |j>|j>`, so `Y >= 0`. The flip of `x` and `y` is `sum_{jj'} e_{j'j}^{(x)} e_{jj'}^{(y)}`, so `Z = sum_{jj'} X_jj' Y_jj'`. Hence `0 <= sum_{jj'} (X + r)_jj' Y_jj' = Z + r sum_j Y_jj = Z + r n_b`. ∎

**End of the proof of Theorem 4.** Given `ε`, choose `β` with `ε_1(β) <= ε/3`, then `c_0` below the bounds of Lemma 3 and with `c_0 M <= ε/3`, then `N_0`. ∎

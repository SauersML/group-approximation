---
rg: 2
id: commutants-normalized-without-ambient-gap-proof
kind: route
title: "Read off a random block size over every block of the commutant of the normal subgroup, and let the two shears move these laws"
target: commutants-normalized-without-ambient-gap
requires:
  - no-one-way-streets-for-sl2z
  - kazhdan-commutants-are-internal
---

[Th] is https://arxiv.org/abs/2609.27795. `tr` is the normalized trace of `M_(d_n)(C)` and `|a|^2 = tr(a* a)`. "Small" means: tends to 0 along the ultrafilter. A statement about contractions is *uniform* if the error does not depend on the contraction. Sequences of contractions define elements of `M`; we write `[a_n]`.

Put `A = Gamma' ∩ M` and `B = N' ∩ M`, so `B <= A`. By the theorem of Alekseev, Liu and Thom both are ultraproducts of unital *-subalgebras `A_n`, `B_n` of `M_(d_n)(C)`. By [Th, Proposition 3.1], as in [Th, Proposition 5.1], we may take `B_n <= A_n` after changes that do not affect `M`. Let `t` be `u` or `l`, with unitary lifts `t_n`. Then

    t* A t <= A,        t* B t = B.                                                    (1)

Indeed, if `a` commutes with `Gamma` and `g` is in `Gamma`, then `t* a t` commutes with `g`, because `a` commutes with `t g t*`. We have to show `A <= t* A t`.

## Step 1. The blocks of `B` form an `eps`-action of `SL_2(Z)`

Let `X_n` be the set of minimal central projections of `B_n`, with weights `mu(x) = tr(x)`. The centre of `B` is the ultraproduct of the centres of `B_n`: average over the unitary group of `B_n`. It is normalized by `u` and `l`.

Let `g` be `u`, `l` or a word in them, and `p_x = g_n x g_n*`. By (1) every contraction in the span of the `p_x` is uniformly close to the centre of `B_n`. Take a random sum of the `p_x` with signs. The mean square distance to the centre of `B_n` is `1 - sum_(x,y) w(x,y)^2/mu(y)`, where `w(x,y) = tr(p_x y)`, and it is small. The numbers `w(x,y)` are a probability measure with both marginals `mu`. So `w(x,y)/mu(y)` is close to 1 for all `(x,y)` outside a set of small `w`-measure. By symmetry the same holds for `w(x,y)/mu(x)`. Such pairs define an injective partial map `x -> y`. Complete it to a bijection `pi_g` of `X_n`. Then

    sum_x | g_n x g_n* - pi_g(x) |^2   is small,                                        (2)

and `pi_g` changes the weights by a small amount in total variation. Two different `y, y'` in `X_n` satisfy `|y - y'|^2 = mu(y) + mu(y')`. So (2) implies `pi_(gh) = pi_g pi_h` outside a set of small weight. If a word `R` in `u` and `l` is 1 in `M`, then its lifts `R_n` satisfy `sum_x |R_n x R_n* - x|^2 <= 4 |R_n - 1|^2`, which is small, so `pi_R(x) = x` for most `x`. (It is enough that `R` acts trivially on the centre of `B`: then conjugation with `R_n` moves every sum of the `x` with signs by a small amount, uniformly, and the average over the signs gives that `sum_x |R_n x R_n* - x|^2` is small.) Hence `X_n` with `pi_u, pi_l` is an `eps_n`-action of `SL_2(Z)` with `eps_n` small. We write `gx` for `pi_g(x)`.

## Step 2. The size and its laws

Write `A_n = ⊕_j M_(r_j)(C) ⊗ 1_(s_j)` with minimal central projections `z_j`. Fix `lambda > 0`. For a number `omega` in `[0,1)` let

    L_n = sum_j floor( log(r_j/s_j)/lambda + omega ) z_j.

It is central in `A_n` and has integer eigenvalues. Choose `omega = omega_n` such that the blocks for which `log(r_j/s_j)/lambda + omega` is within a small distance `kappa_n` of an integer have small total trace. This is possible, since for random `omega` the expected trace is `2 kappa_n`. The order of the choices is: first the lifts `t_n`, the algebras `A_n` and the data from [Th, Proposition 3.1] used in the Lemma below, for `t = u` and `t = l`; then `kappa_n`, which may tend to 0 as slowly as we like; then `omega_n`. For `x` in `X_n`, `x` commutes with `L_n`. Let `nu_x` be the law of `L_n` on `x`:

    nu_x(i) = tr( x 1(L_n = i) ) / mu(x).

**Lemma.** For each `n` let `f_x`, `x` in `X_n`, be nondecreasing functions from the integers to `[-1,1]`. Then in `M`

    t* [ sum_x (tx) f_x(L_n) ] t   <=   [ sum_x x f_x(L_n) ].                           (3)

*Proof.* Put `p_x = t_n* (tx) t_n`, `T = t_n* L_n t_n` and `A_n^- = t_n* A_n t_n`. These `p_x` are orthogonal projections in `A_n^-` with sum 1, `T` is central in `A_n^-`, and `sum_x |p_x - x|^2` is small by (2) for `t^(-1)`. The left side of (3) is represented by `sum_x p_x f_x(T)`. By (1), `A_n^-` is nearly contained in `A_n`. We use [Th, Proposition 3.1]: there are a space of dimension `m_n` with `m_n/d_n -> 1`, algebras `C^- <= C^+` on it, a unital surjective homomorphism `rho : A_n^- -> C^-` and a partial isometry `W` with `1 - W*W` and `1 - WW*` of small trace, such that

* `rho(b) W - W b` is small in 2-norm, uniformly for contractions `b` in `A_n^-`;
* `W z_j = zz_j W`, where the `zz_j` are orthogonal central projections of `C^+` with sum 1, some of them possibly 0;
* if the blocks of `C^-` have sizes `r_i` and multiplicities `s'_i`, and those of `C^+` have sizes `r'_j` and multiplicities `s_j`, then `sum_i r_i |s'_i - s_i| / d_n` and `sum_j s_j |r'_j - r_j| / d_n` are small [Th, (3.3)].

Let `R^- = r_i/s'_i` on block `i` of `C^-` and `R^+ = r'_j/s_j` on block `j` of `C^+`. They commute, and `R^- <= R^+` by [Th, (4.3)], since `r'_j >= r_i` and `s'_i >= s_j` whenever the two blocks meet. Let `L^±` be `floor(log(R^±)/lambda + omega)`. Then `L^- <= L^+`. By the choice of `omega`, and with `kappa_n` tending to 0 slowly enough, `L^-` agrees with `rho(T)`, and `L^+` with `LL = sum_j floor(log(r_j/s_j)/lambda + omega) zz_j`, outside central projections of small trace.

Put `q_x = rho(p_x)`. We claim that for all functions `f_x` with values in `[-1,1]`, uniformly in 2-norm,

    sum_x q_x f_x(L^-) W ≈ W sum_x p_x f_x(T),                                         (4)
    sum_x q_x f_x(L^+) W ≈ W sum_x x f_x(L_n).                                         (5)

(4) is the first property of `W`. For (5) average `W - rho(b)* W b`, which is small, over all `b = sum_x theta_x p_x` with phases `theta_x`. So `W` is close to `W' = sum_x q_x W p_x`. Since `q_x W' = W' p_x`,

    q_x W - W p_x = q_x (W - W') - (W - W') p_x,

and the sum over `x` of the squares of the 2-norms is small. Hence `sum_x |q_x W - W x|^2` is small. Put `W'' = sum_x q_x W x`. We have `q_x W (1-x) = q_x (q_x W - W x)(1-x)`, so `|W - W''|^2 = sum_x |q_x W (1-x)|^2` is small. Since `q_x W'' = W'' x` and `f(LL) W = W f(L_n)`,

    sum_x q_x f_x(LL) W = sum_x q_x W f_x(L_n) ≈ sum_x q_x W'' f_x(L_n) = W'' sum_x x f_x(L_n) ≈ W sum_x x f_x(L_n).

In the first `≈` the square of the error is `sum_x |q_x (W - W'') f_x(L_n)|^2 <= |W - W''|^2`, and in the second we use that `x` commutes with `L_n`, so the sum is a contraction. This proves (5).

`q_x` is in `C^- <= C^+`, so it commutes with `L^-` and `L^+`, and `f_x(L^-) <= f_x(L^+)`. So `sum_x q_x f_x(L^-) <= sum_x q_x f_x(L^+)`. Multiply by `W*` and `W` and use (4), (5). QED

*First consequence.* Take traces in (3) for functions `f_x` that are 0 or indicators of `(i_x, infinity)`. The choice is free, so the errors are uniform, and

    sum_x mu(x) max_i ( nu_(tx)(i, infinity) - nu_x(i, infinity) )^+   is small.

So `nu_(tx) <=_(eps_n) nu_x` outside a set of weight `eps_n`, for a new small `eps_n`. This is the hypothesis of part 2 of `no-one-way-streets-for-sl2z`. With `m_x = (nu_x + nu_(zx))/2` we get:

    the mean over X_n of |Phi(m_(tx), m_x)| is small, for t = u and t = l.              (6)

## Step 3. The law on almost every block is concentrated at one point

Let `psi_x(j) = m_x(-infinity, j) - m_x(j, infinity)`, a nondecreasing function with values in `[-1,1]`, and let `F = [ sum_x x psi_x(L_n) ]`, an element of `A`, and `Y = [ sum_x x psi_(tx)(L_n) ]`.

* `t* F t <= Y`, by (3) with `f_x = psi_(tx)`.
* `F <= Y`, since `m_(tx) <=_(eps_n) m_x` for most `x` gives `psi_(tx) >= psi_x - 2 eps_n`.
* `F` and `Y` have trace 0. The trace of `Y` is the limit of the mean of `Phi(nu_x, m_(tx))`. Since `z` almost preserves the weights, commutes with `t`, and `m_(zx) = m_x` for most `x`, this is the limit of the mean of `Phi(m_x, m_(tx))`, which is 0 by (6). In the same way the trace of `F` is the limit of the mean of `Phi(m_x, m_x) = 0`.

So `t* F t = Y = F`. Hence `F` commutes with `Gamma`, `u` and `l`, so with `N`, and `F` is in `B`. The conditional expectation of `x psi_x(L_n)` onto `B_n` commutes with `B_n` and lies in `x B_n`, so it is a multiple `e_x x` of `x`. Therefore

    sum_x mu(x) sum_j nu_x(j) |psi_x(j) - e_x|^2   is small.                            (7)

So for most `x` there is a set `J` of integers with `nu_x(J)` close to 1 on which `psi_x` is close to `e_x`. Suppose `J` has two elements; let `j < j'` be numbers in `J` with `nu_x` of `J ∩ [j, j']` close to 1. Then `psi_x(j') - psi_x(j) = m_x[j, j') + m_x(j, j'] >= m_x[j, j'] >= nu_x[j, j']/2`, which is close to 1/2 or more. This is a contradiction. So `J` is a single point: for most `x`, `nu_x` is almost the point mass at an integer `j(x)`.

## Step 4. End of the proof

By Step 2, `j(ux) <= j(x)` and `j(lx) <= j(x)` for most `x`. By part 1 of `no-one-way-streets-for-sl2z`, `j(tx) = j(x)` for most `x`.

Use (4) and (5) with `f_x` the indicator of `j(tx)` in (4) and of `j(x)` in (5). The right sides are close to `W`: for (5) this is the concentration of `nu_x`, and for (4) it is the concentration of `nu_(tx)`, conjugated by `t`. So `L^- = j(tx)` and `L^+ = j(x)` on `q_x`, up to small trace in total. Hence `L^- = L^+` outside a projection of small trace, and there `R^+/R^- < e^lambda`. By [Th, Lemma 4.1] every contraction in `C^+` is within

    sqrt(2) ( tr(1 - R^-/R^+) )^(1/2)  <=  sqrt(2 lambda) + small

of `C^-` in 2-norm. In `M` this says that every contraction in `A` is within `sqrt(2 lambda)` of `t* A t`. The algebras do not depend on `lambda`, and `lambda > 0` was arbitrary. So `A <= t* A t`. QED

## Two remarks on one compressor

*With `N`.* Let `Gamma <= N` have property (T), `u Gamma u^(-1) <= Gamma`, `u N u^(-1) = N` and `N <= <Gamma, u>`. Then `u` normalizes `Gamma`. Let `K` be the union of the increasing groups `u^(-n) Gamma u^n`. It is normal in `<Gamma, u>`, and the quotient is cyclic. If the quotient is infinite, the image of `N` in it is trivial by property (T), so `N <= K`. Since `N` is finitely generated, `N <= u^(-m) Gamma u^m` for some `m`, and `N = u^m N u^(-m) <= Gamma`. So `Gamma = N`. If the quotient is finite, some `u^k` with `k >= 1` is in `u^(-m) Gamma u^m` for some `m`, so in `Gamma`. Then `Gamma = u^k Gamma u^(-k) <= u Gamma u^(-1) <= Gamma`.

*Without `N`.* Let `Gamma = EL_3(F_5[X, Y])`, and let `u` fix `X` and send `Y` to `XY`. We give matrix models of `<Gamma, u>` in which the commutant of `Gamma` is not normalized by `u`. Fix `L`, let `m = L + 1`, and let `P` be the finite group `EL_3` over `F_5[X, Z]/(X^(m+1), Z^2)`. For `i = 1, ..., m` let `theta_i : Gamma -> P` be induced by `X -> X`, `Y -> X^(m-i) Z`, with image `P_i`. Then `P_1 < P_2 < ... < P_m`, all different, and `theta_i(g) = theta_(i+1)(u g u^(-1))`. Take `L` copies of `l^2(P)`. Let `g` in `Gamma` act on the copy with number `i` as left multiplication by `theta_i(g)`, and let `u` be the cyclic permutation of the copies that sends copy `i` to copy `i+1`. The relation between `u` and `Gamma` holds on all copies except one. So for `L -> infinity` we get a homomorphism of `<Gamma, u>` to `U(M)`, and `u^(-1) g u` acts on copy `i < L` as `theta_(i+1)(g)`. On copy `i` let `v` be multiplication by a function `P -> {1, -1}` that is constant on the cosets `P_i x` and on every coset `P_(i+1) x` takes each of the two values on at least a third of the points. Then `v` commutes with `Gamma`. But the mean of `v` over left multiplication by `P_(i+1)` has absolute value at most 1/3, so `v` is far from the commutant of `u^(-1) Gamma u`, on every copy, and by property (T) one of finitely many generators of this group moves `v` by a fixed amount. QED

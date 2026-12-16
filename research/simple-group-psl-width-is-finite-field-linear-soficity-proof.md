---
rg: 2
id: simple-group-psl-width-is-finite-field-linear-soficity-proof
kind: route
title: Cover commutators of a fixed template, proportional case by Liebeck--Shalev on the projective collapse, near-scalar case after displacing the moved subspace
target: simple-group-psl-width-is-finite-field-linear-soficity
requires: [liebeck-shalev-normal-subset-covering, simple-group-support-and-semisimple-rank-models-collapse, simple-group-relator-width-in-finite-simple-targets]
---

`G = <X | R>` is infinite, finitely presented and simple. `Cons_K(S)` is the set of products of at most
`K` `Q`-conjugates of elements of `S^(+-1)`. `c` is the constant of item 1 of
`liebeck-shalev-normal-subset-covering`. One may assume `c >= 1`. Two facts are used for finite groups.
- **(E1)** Let `Q` be a finite group, `a in Q^X`, and `N` a normal subgroup that contains all relator values `r(a)`. Then every `a_x` is in `N`. Indeed `x -> a_x N` defines a
  homomorphism from `G` to the finite group `Q/N`, and an infinite simple group has no nontrivial finite quotient.
- **(E2)** In a finite group `H`, every element of the normal closure of a set `S` is a product of at most `|H|` conjugates of elements of `S^(+-1)`. In a shortest such product the
  partial products are distinct.

## 0. Uniform collapse (Theorem item 0)

*Written out on 2026-12-15. The text before that pointed to lemmas inside another proof.*

Let `L >= 1` bound the lengths of the relators. For a word `w` let `w_x` be the exponent sum of `x` in `w`. Since `H_1(G) = 0`, there are integers `c_(x,r)` such that for all `x, y in X` the sum
`sum_r c_(x,r) r_y` is `1` if `x = y` and `0` otherwise. Put `eta_0 = 1/(4(|R|L + 1))`.

**Lemma 0.** Let `V` be a finite-dimensional space over any field, `a in GL(V)^X`, `M = max_x rk(a_x - 1) > 0`, and `U` the intersection of the spaces `ker(a_x - 1)`. Suppose
`rk(r(a) - 1) <= delta M` for all `r in R`, with `|R| delta < 1/4`. Let `z_x` be the map that `a_x` induces on `Z = V/U`. Then `rk(z_x - 1) > eta_0 M` for some `x`.

*Proof.* Suppose `rk(z_x - 1) <= eta_0 M` for all `x`. Choose a complement `Y` of `U`, so `V = U (+) Y`. As `a_x` is the identity on `U`, we have `a_x = 1 + N_x + E_x`, where `N_x` maps `Y` to `U` and kills
`U`, and `E_x` is `z_x - 1` on `Y` and `0` on `U`. So `rk E_x <= eta_0 M`. In block form `a_x^-1 = 1 - N_x + E'_x`, where `E'_x` kills `U` and factors through `z_x^-1 - 1`, so `rk E'_x <= eta_0 M`.
All products `N_x N_y` are `0`. Replace the factors of `r(a)` one at a time by `1 +- N_x`; each replacement changes the product in rank at most `eta_0 M`. So `r(a) - 1` and `sum_y r_y N_y` differ in rank at most
`L eta_0 M`, and `sum_y r_y N_y` has rank at most `(delta + L eta_0) M`. Since `N_x = sum_r c_(x,r) sum_y r_y N_y`, and an integer multiple of a matrix has no larger rank, `rk N_x <= |R|(delta + L eta_0) M`.
For the `x` with `rk(a_x - 1) = M` this gives `M <= |R|(delta + L eta_0) M + eta_0 M < M/4 + M/4`, a contradiction. QED

- **One constant for all finite fields.** Suppose no `delta_0` works in the first inequality. Then there are tuples `a^(i)` over finite fields `F_(q_i)` with `M_i > 0` and relator ranks at most `delta_i M_i`,
  `delta_i -> 0`. By Lemma 0 some generator has rank more than `eta_0 M_i` on `Z_i = V_i/U_i`. Pass to a subsequence on which it is one fixed generator `x_0`.
  - `dim Z_i <= |X| M_i`, so `x_0` has normalized rank more than `eta_0/|X|` on `Z_i`.
  - `dim Z_i > eta_0 M_i`, so relators have normalized rank less than `delta_i/eta_0` on `Z_i`.
  - Along a nonprincipal ultrafilter `omega` this gives a homomorphism `G -> prod_omega GL(Z_i)/N_omega` that is nontrivial on `x_0`. It is injective by simplicity, so `G` is linear sofic over finite fields.
- **Projective form.** Item 4 of `simple-group-support-and-semisimple-rank-models-collapse` states `n min(rho(g), n/2) <= rk(Ad(g) - 1) <= 2 n rho(g)` for `g in GL_n(F)`. Apply the first inequality to the tuple
  `Ad(a)` in `GL(End(V))`, over the same field and with the same `delta_0`, and divide by `2n`.
- **Fixed characteristic.** If every `q_i` is a power of `p`, restriction of scalars to `F_p` gives `F_p`-linear soficity instead.

## 1. The template

`H_1(G) = 0`, so `x in [F, F] <<R>>` for each `x in X`. Fix, once for all `x`, words with
```text
x = [u_(x,1), v_(x,1)] ... [u_(x,J), v_(x,J)] · n_x   in F(X),   n_x a product of J' conjugates of R^(+-1).
```
For every group `Q` and `a in Q^X`: `a_x = prod_j [u_(x,j)(a), v_(x,j)(a)] · n_x(a)` with
`n_x(a) in Cons_(J')(R(a))`.

**(T) If every commutator `[u(a), v(a)]` of template words lies in `Cons_(K_1)(R(a))`, then
`w_Q(a) <= J K_1 + J'`.**

**(Z) Centre trick.** Let `Z` be central in `Q`, `S` a normal subset of `Q`, and `u in S^k Z`. Write
`u = s z` with `s in S^k`. Then `[u, v] = [s, v] = s · (v s^-1 v^-1)`, a product of `2k` conjugates of
elements of `S^(+-1)`.

A tuple in `SL_n(q)/Z_0` lifts to `SL_n(q)`, and `Cons_K` in `SL_n(q)` maps into `Cons_K` in the quotient.
So it suffices to treat `Q = SL_n(q)`. Assume (i), and let `delta_0 <= 1` be the uniform constant of
Section 0. Put `eta = delta_0/(16|X|)` and `D = ceil(32|X|/delta_0) + 3`. Then `D^2 >= 32 D |X|/delta_0 >= 8/eta`.

## 2. Class sizes in `GL_d(q)`

For `h in GL_d(q)`, the centralizer is the unit group of the centralizer algebra `C(h)`. Its
dimension is `d^2 - rk(Ad(h) - 1)`, so `dim C(h) <= d max(d - rho(h), d/2)` by the inequality quoted in Section 0. So
```text
|h^(GL_d(q))| >= |GL_d(q)| / q^(dim C(h)) >= c_0 q^(d min(rho(h), d/2)),   c_0 = prod_(i>=1)(1 - 2^-i) > 1/4 .
```
- The `SL_d(q)`-class has `|SL_d(q)|/|C_(SL)(h)| >= |SL_d(q)|/|C_(GL)(h)| = |h^(GL_d)|/(q - 1)` elements.
- Its image in `PSL_d(q)` has at least `|h^(GL_d)|/(q - 1)^2` elements.
- So if `h in SL_d(q)`, its image class `Sbar` satisfies
  ```text
  log|Sbar| >= d min(rho(h), d/2) log q - 2 log q - log 4 ,   log|PSL_d(q)| <= d^2 log q .   (2.1)
  ```

## 3. Bounded rank

Let `n < D`, and fix a template commutator `[u(a), v(a)]`.
- **Central relators.** If every relator value is central, then by (E1) in `PSL_n(q)` every `a_x` is
  central. Every commutator is then `1`.
- **A non-central relator.** Otherwise its class `Sbar` in `PSL_n(q)` is nontrivial.
  - Let `(n, q)` be outside the finitely many pairs with `q < q_1(D)`. By item 3 of the import,
    `|Sbar| - 1 >= c' q^(n-1)`, which is `>= q^(1/2)` for `q >= q_1(D)`.
  - So `Sbar^k = PSL_n(q)` with `k = ceil(2 c n^2) <= 2 c D^2` (as `c >= 1` and `n < D`), and (Z) gives `[u(a), v(a)] in Cons_(4cD^2)`.
- **Small cases.** The finitely many pairs with `q < q_1(D)`, and `SL_2(2)`, `SL_2(3)`, are bounded by
  (E1) and (E2) with `K <= max |SL_n(q)|`.

## 4. Proportional case: `P := max_x rho(a_x) >= n/(8|X|)`

- **A relator far from the scalars.** By Section 0, some relator value `h = r*(a)` has
  `rho(h) >= (delta_0/2) min(P, n/2) >= eta n`.
- **Class size.** Assume `n >= D` (otherwise Section 3 applies), so `n^2 >= 8/eta`. By (2.1),
  `log|Sbar| >= eta n^2 log q - 4 log q >= (eta/2) n^2 log q`.
- **Covering.** Liebeck--Shalev gives `Sbar^(k_1) = PSL_n(q)` with `k_1 = ceil(2c/eta)`. So every
  `u(a) in S^(k_1) Z`, and by (Z) every commutator lies in `Cons_(2 k_1)(R(a))`.

## 5. Near-scalar case: `P < n/(8|X|)`

If `P = 0`, every `a_x` is scalar and every commutator is `1`. Assume `P >= 1`.

**5.1 Divide out scalars.**
- Choose `lambda_x in F_q^x` with `rk(a_x - lambda_x) = rho(a_x)`, and put `b_x = lambda_x^-1 a_x in GL_n(q)`.
- For every word, `u(a) = lambda_u u(b)` with `lambda_u` a scalar. So `[u(a), v(a)] = [u(b), v(b)]` and
  `r(a) = lambda_r r(b)`.
- `max_x rk(b_x - 1) = P`.

**5.2 Localize.**
- Put `U = ∩_x ker(b_x - 1)` (codimension `<= |X| P`), `I = sum_x im(b_x - 1)` and `C` a complement
  of `U`. Let `W = I + C`, so `d_0 = dim W <= 2|X| P`.
- Each `b_x^(+-1)` maps `W` into `W + I = W`. Since `W + U = V`, a complement `W'` of `W ∩ U` in `U`
  gives `V = W (+) W'`.
- So every word in `b` lies in `GL(W) x 1_(W')`.
- `d_0 >= 1` and `4 d_0 < n`.

**5.3 A relator of rank proportional to `P`.** The first inequality of Section 0 for the tuple `b` gives `r*` with
`t := rk(h_0 - 1) >= delta_0 P`, where `h_0 = r*(b)`. Also `t <= d_0`.

**5.4 Displacement.**
- Split `W' = W_1 (+) W_3 (+) W_4` with `dim W_1 = d_0` and `dim W_3 = d - 2 d_0`, where
  `d = max(4 d_0, D)`. Assume `n >= D` (otherwise Section 3 applies), so `d <= n`. Choose an
  isomorphism `sigma : W -> W_1`.
- Define `y` by `y(w + w_1) = -sigma^-1 w_1 + sigma w` on `W (+) W_1`, and the identity on `W_3 (+) W_4`.
  Its determinant is `(-1)^(d_0) det(-sigma^-1) det(sigma) = 1`, so `y in SL_n(q)`.
- Then
  ```text
  h := [r*(a), y] = [h_0, y] = h_0 · y h_0^-1 y^-1 = h_0|_W (+) sigma h_0|_W^-1 sigma^-1 (+) 1_(W_3 (+) W_4),
  ```
  and `h in Cons_2(R(a))`.
- `h` lies in `SL(W''') x 1`, with `W''' = W (+) W_1 (+) W_3` of dimension `d`.
  - `rk(h - 1) = 2t`.
  - The fixed space of `h` on `W'''` has dimension `>= d - 2t >= d/2`.
  - For `lambda != 1`, `rk(h|_(W''') - lambda) >= d/2 >= 2t`.
  - So `rho(h|_(W''')) = 2t <= d/2`.

**5.5 Cover in `SL(W''')`.** Let `S` be the `SL(W''')`-class of `h|_(W''')`. It is non-central.
- **Rank against dimension.**
  - If `d = 4 d_0`, then `d <= 8|X| P` and `2td >= 2 delta_0 P d >= delta_0 d^2 / (4|X|)`.
  - If `d = D > 4 d_0`, then `2td >= 2 delta_0 d >= 2 delta_0 d^2 / D`.
  - Either way `2td >= delta_0 d^2 / (4|X| D)`.
- **Class size.** By (2.1),
  `log|Sbar| >= (delta_0/(4|X|D)) d^2 log q - 4 log q >= (delta_0/(8|X|D)) d^2 log q`, because
  `d >= D` gives `(delta_0/(8|X|D)) d^2 >= delta_0 D/(8|X|) >= 4`.
- **Covering.** Liebeck--Shalev in the simple group `PSL_d(q)` (`d >= 3`) gives `Sbar^(k_2) = PSL(W''')`
  with `k_2 = ceil(8c|X|D/delta_0)`.
- **Commutators.** Take template words `u`, `v`, and put `delta_u = det(u(b)|_W)`.
  - Let `u~ = u(b)|_W (+) diag(delta_u^-1, 1, ..., 1)` on `W (+) (W_1 (+) W_3)`, with the diagonal on a
    fixed basis of `W_1 (+) W_3`. Define `v~` likewise.
  - Then `u~, v~ in SL(W''')`, and diagonal matrices commute, so
    `[u~, v~] = [u(b)|_W, v(b)|_W] (+) 1`. This is `[u(a), v(a)]` restricted to `W'''`.
  - `u~ in S^(k_2) Z(SL(W'''))`. By (Z), `[u(a), v(a)]` is a product of `2 k_2` `SL(W''')`-conjugates
    of `h^(+-1)`.
  - Conjugators in `SL(W''') x 1_(W_4) <= SL_n(q)` are allowed. With `h in Cons_2(R(a))`, this gives
    `[u(a), v(a)] in Cons_(4 k_2)(R(a))`.

## 6. Conclusion of (i) => (ii), and the converse

- **(i) => (ii).** By (T), `w_Q(a) <= J max(4 c D^2, 2 k_1, 4 k_2, max_(n<D, q<q_1) |SL_n(q)|) + J'`. The maximum also runs over
  `SL_2(2)` and `SL_2(3)`. No constant depends on `n` or `q`. Under "not `F_p`-linear sofic", Section 0 gives `delta_0` uniform over
  `F_(p^e)`, and the same proof gives item 2.
- **(ii) => (iii).** For a bi-invariant length, `l(a_x) <= K max_r l(r(a))`, as in part (C) of
  `simple-group-relator-width-in-finite-simple-targets`.
- **(iii) => (i).** Suppose `G` embeds in `prod_omega GL_(n_i)(F_(q_i))/N_omega`, with generator lifts `a^(i)`.
  - Relators have `rk(r(a^(i)) - 1) <= eps_i n_i` with `eps_i -> 0` along `omega`. Some `x_0` has
    `rk(a^(i)_(x_0) - 1) >= alpha n_i`.
  - Put `a~_x = a_x (+) 1_(n_i) (+) a_x^(-T) in SL_(3 n_i)(q_i)`. Then `rho(r(a~)) <= 2 eps_i n_i`, and
    `rho(a~_(x_0)) >= min(2 alpha n_i, n_i)`, because `1_(n_i)` forces `rk(a~ - lambda) >= n_i` for
    `lambda != 1`.
  - `rho` is invariant under scalars and conjugation and subadditive, so `l = rho/(3 n_i)` is a
    bi-invariant length on `PSL_(3 n_i)(q_i)`, with `l(a~_(x_0)) >= min(2 alpha, 1)/3` and relator lengths at most `2 eps_i/3`. After multiplying `l` by the constant
    `3/min(2 alpha, 1)` these are weak models, contradicting (iii).
  - The same estimate shows `w` is unbounded, contradicting (ii) directly.

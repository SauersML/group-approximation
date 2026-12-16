VERDICT: correct
REVIEWER: ref-kept-1
PROVER: ga-recognize

Note by the author, added at landing. The seven small omissions at the end were filled in with the words given there. This review covers Sections 1 to 3 and part 1 of Section 4; the second review covers the rest. File names such as `out/...` and `src/...` are those of a private work folder; Text L is `qi-kept-subgroups-contain-second-centre`, Text K is `stiff-cone-qi-are-affine-modulo-second-centre`, [R] is the route of `rigid-cone-nilpotent-groups-qi-iff-isomorphic`. The reviewer is an AI.

Scope: Text K (`out/kept-route.md`), Sections 1, 2, 3, every line, by hand. Also Section 4, part 1 (the count of layers). The statements of [R] (`out/rigid-route.md`) are taken as given. I recomputed only the parts of [R] that Text K uses again: Lemma 1, the second layer in Lemma 4, (4), (5), (7), and the replacement of the quadratic term in Proposition 2. I did not check Section 4 part 2, Section 5 or Section 6. No calculation was run on a computer.

Result: no false sentence and no counterexample found. The telescoping is right. There are seven small omissions (list at the end); each is filled in one or two lines, and none changes a statement.

## Section 1

**Lemma 1, q > 1.** Module with generators `V_q* + ... + V_s*`, relations for `i > q` only.
- Degrees: `w_i` has degree `q-i`, `R_(i,j)` has degree `q+1-i`, so the coefficient has degree `N-(q+1-i) = N+i-q-1`. Correct, and positive.
- (a): a point `xi`, not 0, in the support gives `(w_q,...,w_s)`, not 0, with `xi(x)w_i = [w_(i-1),x]` for `i > q`. With `xi(x_0) = 1`, `w_i = [w_(i-1),x_0]`, so `w_q = 0` would give `w = 0`. With `w_(s+1) = 0` the relation also holds for `i = s+1`. For `x` in the kernel of `xi`, `[w_i,x] = 0` for all `i >= q`. Then `[w_i,[x_0,y]] = [w_(i+1),y] + 0 = 0`, and by induction `[w_i,V_b] = 0` for `b >= 2`. So `ad w_q` is `x -> xi(x)w_(q+1)` on `V_1` and 0 on the rest: rank at most 1. Only indices `>= q` are used. Correct.
- (b) does not see `q`. The trace argument is correct.
- `q <= s-1` is needed (for `q = s` there are no relations), and it is respected at each use: `q = 2 <= s-1`; `q = k+1 <= s-1`; `q = k+2 <= s-1` because there `k <= s-3`.

**Direct check in the free case.** Free group of class 3 on two generators, `q = 2`: `w_2 = kappa`, `w_3 = (c_1,c_2)`, `X_1c_1 = kappa + b_1`, `X_2c_1 = b_2`. Since `[X_2,[X_2,X_1]]` is central, I get
`X_2^3 kappa = [X_2,[X_2,X_1]] b_2 + 2 X_2^2 X_1 b_2 - X_2 X_1 X_2 b_2 - X_2^3 b_1`,
so the third derivative of `kappa` is of order 3 in the errors, as the lemma says. The same holds for `X_1^3 kappa` with `c_2`.

**Test functions.** `X_j psi` and the derivatives by right-invariant fields are orthogonal to the polynomials of degree less than `N`, because both kinds of fields lower the degree by 1.

**(1).** `X_j w^_i = l^(q+1-i)(X_j w_i)(d_l p)` and `[w^_(i-1),x_j] = l^(q+1-i)[w_(i-1),x_j](d_l p)`. So the error is `l^(q+1-i) R_(i,j)(d_l p)`, at most `B`; `w^_q = w_q(d_l p)`. Correct.

## Section 2

**(2).** `Y_m(o) = - integral of v_o(d_m p) eta(p) dp`. Substitution gives `D_i(o) = integral of v_o(d_(2^i)p) (eta(p) - 2^-Q eta(d_(1/2)p)) dp`. Sign and factor are right. `psi` is orthogonal to the polynomials of degree less than `N`, since both parts give `P(1)`.

**(3).** Lemma 4 of [R] gives `|R_(k,j)| <= C_0 S^2 l^(k-3)`, which is `B l^(k-q-1)` for `q = 2`. One derivative moves to `psi` with the factor `1/l`; `S^2/l = C l^(-1/2)`. Correct.

**The fixed function `u_j` in (4).** I recomputed this for the test function `psi` used here.
- Second layer: `X_j w_2 = Gamma_(j,2) + [w_1,x_j + X_j w_1] - (1/2)[w_1,X_j w_1]`. This is the formula in the text.
- Identity (5) of [R] is right. With `m = l`, three terms are `O(l^(1/4) l^(-3/4))`, and `X_j[w_1^l,y]` gives `O(l^(1/2)/l)` after moving the derivative.
- `[Y_l,X_j Y_l]`: the step from `2^n` to `2^(n+1)` is `X_j[D_n,Y_(2^n)]` plus terms `O(2^(-n/2))`. The latter have a uniformly convergent sum with tail `O(l^(-1/2))`. The sum of the `[D_n,Y_(2^n)]`, `n < i`, is `O(l^(1/2))`, and one derivative gives `1/l`.
- So `u_j = Gamma_(j,2) + (1/2)([Y_1,X_jY_1] + the full sum)`. It is bounded and continuous on `O`, and it depends neither on `i` nor on the test function. The argument uses only that `psi` is smooth with compact support. So the replacement is really what the proof in [R] gives.

**Telescoping, (4) and (5).** The integral of `u_j(oPi(d_l p)) 2^-Q eta(d_(1/2)p)` is, with `p = d_2 q`, the integral of `u_j(oPi(d_(2l)q)) eta(q)`. So the integral in (4) is exactly `u_j^[2^i](o) - u_j^[2^(i+1)](o)`, at the same point `o` for all `i`. The sum is `u_j^[2^i] - u_j^[1]` plus a convergent series of errors. Bounded by `2 sup|u_j|` times the `L^1` norm of `eta`, plus a constant. Correct.

Why this is not too good to be true: at scale `l`, `w_2` is a polynomial up to `S^2`, so the mean slope of `w_2` changes from `l` to `2l` only by `S^2/l`, which is summable. The mean slope is the mean of `[w_1,x_j] + u_j`. So the mean of `w_1` is bounded. The step fails exactly where it should: in class 2 there is no layer above `w_2`, and `w_2` is not near a polynomial.

**End.** `v -> ([v,x_j])_j` is injective on `V_1` by `(B_1)`. The limit `m -> infinity` gives `|v_o(p)| <= 2 sup|Y_m|`. Correct.

## Section 3

**Start.** `b` is `v_o` for `o = f_1`, so it is bounded; `f(z)exp(-b(z))` has first layer `f(1)_1 + z_1`.

**Cocycle and average.** `n(o,gh) = n(o,g) + n(og,h) - t(g,h)` has the right sign for `e(g)e(h) = e(gh)exp(-t)`. The average keeps the equation because `mu` is invariant under `o -> og`. The homomorphism kills `G_(k+2)`, is onto, and the dimensions agree. `y = n(o,g) - n(g)` satisfies (6) and has mean 0.

**Frame, (7), (8).** `W^-1X_jW = Gamma_j - Ad(W^-1)a_j`. Modulo `H_(k+2)`, `A(p) = phi_(k+1)(Pi p)`, so `w_(k+1) = y(o,Pi p)`. `Ad(W^-1)a_j = a_j - [w_(k+1),x_j]` modulo `h_(k+3)`, so the bracket has the sign `+` in (8). The quadratic term lies in `h_(2k+2)`, beyond layer `k+2` for `k >= 1`. So here `u_j` is a fixed function without any replacement argument.

**(9).** All exponents checked.
- One `w_b`, `b <= i-2`: `l^(b-k-1)S <= l^(i-k-3)S`.
- `m >= 2` with `a_j`: `l^(i-1-m(k+1))S^m <= C l^(i-2-mk)S`, and `mk >= k+1` for `m >= 2`, `k >= 1`.
- `X_jw_b`, `b >= k+2`, with `m >= 1`: `l^(i-k-2-m(k+1))S^(m+1) <= C l^(i-k-2-mk)S`. Here `b < i`, so the induction covers it.
- `X_jw_(k+1)`: `l^(i-(k+1)(m+1))S^m <= C l^(i-k-2-mk)S`.
- The list is complete: a term has either one `a_j` or one `X_jw_b`, and brackets of `h` outside `c` only raise the layer, which is covered by "at most `i`".

**(10).** `q = k+1`: `R_(k+2,j) = u_j` is bounded, and (9) with `S = Cl` gives `C l^(i-k-2) = C l^(i-q-1)`. Correct.

**`lambda_j = 0`.** `X_jv_o^m(p)` is the integral of `v_(oPi(p))` against a function with integral 0, so it is a continuous function of `oPi(p)`. Differences for `2^i`, `2^(i+1)` are `O(2^-i)`, uniformly. Second derivatives are `O(m^-2 * m)`. So the limit is constant on orbits. The orbit of `f_1` is `{f_z}`, which is dense by definition, so the limit is constant on `O`; ergodicity is not needed. Its mean is 0 by Fubini. Correct, and this is where the choice of `phi_(k+1)` by the same `mu` is used.

**The logarithm.** `|Y_m| <= C(1 + log m)`, `|v_o^m(p) - v_o^m(1)| <= C|p|/m`. Correct.

**(12), (13).** `q = k+2`: (9) gives `B = CS` with `S = C log(2+l)`. The error `2^-i(1+i)` is summable. Telescoping as in (5), same signs. `(B_(k+2))` contains `(B_(k+1))`, so `v -> [v,V_1]` is injective on `V_(k+1)`. Correct. (With `S = Cl` the errors would not be summable; so the logarithm step is needed first.)

**Changing `f`.** Section 3 uses of `f` only: exactness, `phi_1 = 1`, and bounded `Gamma_j` with bounded derivatives. All three survive `f -> f exp(-y_1)`. `O`, `mu`, `y` are chosen anew each time. There are finitely many steps, so the distances add up to a bounded one.

**Count.** Start needs `(B_2)`; the step `k -> k+1` needs `(B_(k+2))`, `k+2 <= s-1`. So `(B_j)` gives exactness up to layer `j-1`. Correct.

## The test in the brief, and the search for a counterexample

Free nilpotent, class 3, `f(z) = exp(log(2+|z|)v)z`, `v` in `V_1`. I agree with the theorem.
- *Not a quasi-isometry.* Take `w = exp(ty)`, `y` in `V_1` with `[y,[y,v]]` not 0, and `z = exp((t+1)y)`. Then `f(w)^-1f(z) = (w^-1exp(cv)w)(w^-1z)` with `c` about `1/t`. The `V_3`-part of `w^-1exp(cv)w` is `(c t^2/2)[y,[y,v]]`, of size about `t`, so the distance is at least a constant times `t^(1/3)`, while `d(w,z)` is bounded.
- *No correction by `k(z)` in `H_2`.* With `a = log(2+|z|)`, a correction leads to `X_j kappa = [av,x_j] + bounded` in layer 2 and `X_j w_3 = [kappa,x_j] + bounded` in layer 3. By Lemma 1 for `q = 2` (the formula for `X_2^3 kappa` above is one case of it) `kappa` is a polynomial up to `O(1)` at every scale, in the sense of averages. So its mean slopes at the scales `2^i` stay bounded, and `a` would be bounded.
- For this map (A) is not needed: Section 2 uses (A) only through the power bound `|v_o(p)| <= C(1+|p|)^(1/4)`, which is clear here. I did not check whether (A) is known for the free groups of class 3.

Other attempts, all failed:
- Unipotent 5 x 5 matrices, adding a function `b` to the first row, `b_2 = log`, so `X b_3 = b_2`, `Y b_4 = b_3`, up to bounded terms. Because `[X,[X,Y]] = 0`, `X^2 b_3` is of order 2 in bounded errors. This excludes `b_3 = x log|x|` and `b_3 = x log(2+|u|)`. It agrees with `(B_2)`.
- Class 2, and class 3 with `v` in layer 2: logarithms exist, and the theorem allows both (`k = s-2`, or no `(B_2)`).
- Non-graded `H` (higher parts in `a_j`): only terms with `b <= i-2`, already in (9).

## Small omissions, with replacements word for word

1. Section 1, one `N` for all `q`. After "`eta` is chosen for this `N`." add: "(If Lemma 1 holds for `N`, it holds for `N+1`: apply one more derivative from the left.)"

2. Section 2, the condition `S <= l` of Lemma 4 in [R]. After "for `L = 1`, `l = 2^i` and `S = C_0 l^(1/4)`." add: "The condition `S <= l` fails only for finitely many `i`; for these (3) and (4) are trivial, since all functions in them are bounded for bounded `l`."

3. Section 2, the test function. Replace "The proof of Proposition 2 in [R] shows that in an integral against `psi`" by: "The part of the proof of Proposition 2 in [R] that treats the quadratic term uses of the test function only that it is smooth with compact support. So it shows that in an integral against `psi`".

4. Section 3, `phi_1`. The sentence "its component in `V_1` is `x_j`" needs `phi_1 = 1`, which the definition of *exact* does not say. At the end of *Start* add: "Here `phi_1` is the identity of `V_1`, by our choice of the identification. All later `phi_k` induce it, and we assume this in Proposition 2."

5. Section 3, `m`. Replace "So `X_j v_o^m(p)` converges for `m -> infinity`" by "So `X_j v_o^m(p)` converges for `m = 2^i -> infinity`", and after (11) add: "for all powers `m` of 2."

6. Section 3, second derivatives; (2) in [R] is stated for one derivative. Replace "The second derivatives `X_i X_j v_o^m` are at most `C/m`, by (7) and (2) in [R]." by: "The second derivatives `X_i X_j v_o^m(p)` are, as in (2) of [R], `m^-2` times the integral of `v_(oPi(p))(d_m q)` against a fixed smooth function of `q` with compact support and integral 0. By (7), `|v_(oPi(p))(d_m q)| <= C m` there. So they are at most `C/m`."

7. Section 3, *The next step*; the continuity of `Gamma_j` on the new `O` needs second derivatives, too. Replace "has bounded derivatives, by (7)," by: "all left-invariant derivatives of its `Gamma_j` are bounded, since by (7) the derivatives of `y_1` are those of the components `Gamma_(j,k+1) - a_(j,k+1)`,". In *Start* replace "smooth with bounded derivatives" by "smooth, with all left-invariant derivatives of its `Gamma_j` bounded".

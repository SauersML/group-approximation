VERDICT: correct
REVIEWER: ga-qi6-referee-2
PROVER: ga-recognize

Reviewed: `out/q-claim.md` and `out/q-route.md`, together with the route for the model filiform cone that it quotes, called [R] as in the draft. Everything was checked by hand; no computer algebra was used. No error and no gap was found. The remarks at the end are about wording and small omitted lines.

## 1. Where [R] breaks, written down before the new proof was opened

After reading only the claim and [R], I expected these problems.

1. *Xie's theorem is not available for `Q_n`.* One needs the bilipschitz maps of `Q_n`. The graded automorphisms are diagonal: `a -> lambda a + tau y_1` sends `[a,y_(n-1)] = 0` to `tau lambda^(n-2) mu y_n`, so `tau = 0`.
2. *The scale of `y_n` is forced*: `T^2 S^(n-2)`, because `y_n = [y_1,y_(n-1)]`. The brackets `d_ij y_n` with `i+j < n` must disappear in the limit.
3. *Formula (b) of [R], Lemma 4 fails to be proved in the direction `y_n`.* Cutting `y_n^(T^2 S^(n-2) x)` into pieces of size `S^n` gives about `(T/S)^2` pieces, and the errors in the coordinate `n_k`, `k < n`, add up to `(T/S) o(1)`. Without cutting, the error in `n_k` is `o((T/S)^(2k/n - 1))`, which is good only for `2k <= n`, and the error in `U` is `o((T/S)^(2/n))`, which is not good at all. For `n = 5` this leaves `u` and `n_3` along `y_5` open. This is the place where "long in coordinates, short in distance" really hurts, because Steps 2 to 4 of [R] use words that contain `y_n`.
4. *Dividing by the center is not allowed for `f` itself*, so the limit map must be built with values in the full group `H'`.

Repair I expected: existence of the limit from the directions `a, y_1` alone, since they generate; `n_1, n_2` along `y_n` from one uncut displacement; `u` along `y_n` by commuting `y_n^x` with `y_1^t`; `n_3` along `y_n` from a commutator of `y_1` and `y_(n-1)`, but only after `u` is known to be constant along `y_(n-1)` and `y_n`.

The draft deals with all four points, and in this order: Lemma 1; (1); (4) with Steps 1, 2 and 3'; Section 2.

## 2. Section 0

- `[a,y_(n-1)]` lies in `g^n`, has class 0 and `g^(n+1) = 0`, so it is 0. For `i+j = n` the bracket is the graded one, for `i+j > n` it is 0, for `i+j < n` it lies in `g^(i+j+1)`. Correct.
- The center is `R y_n`: the leading class of a central element is central in the graded algebra, so it lies in degree `n`.
- (1): `D^-1 [D y_i, D y_j]` has the coefficient `c_ij^k T^2 S^(i+j-2) / (T S^(k-1)) = c_ij^k T/S^(k-i-j+1)` at `y_k` and `d_ij S^(i+j-n)` at `y_n`; `[a,y_i]` stays `y_(i+1)`. With `T <= S^(e+1)` and `S -> infinity` everything converges to (3), because `c_ij^k = 0` for `k < i+j+e` in both groups.
- For `S = T = r` this is the usual scaling, with `r^n` on `y_n`.

## 3. Lemma 1 (bilipschitz maps of Q_n)

*Attempts to build a map that is not affine.* A map that sends lines in the directions `a`, `y_1` to such lines is given by `a -> s' a`, `y_1 -> v' y_1`; I also tried the shears.
- Shear `a -> a + g(U) y_1`, `y_1 -> y_1` (this one exists in `L_n`): the relation `[a,y_(n-1)] = 0` becomes `g y_n = 0`. Not possible.
- Shear `y_1 -> y_1 + h(V) a`: `[y_1,y_2] = 0` becomes `h y_3 = 0`. Not possible.
- Change along the center, `p -> p y_n^(h(p))`: contact forces `h` to be constant in the directions `a, y_1`, so it is constant.
- `y_1 -> v'(V) y_1`: `[y_1,y_2] = 0` becomes `v' v'' y_2 = 0`, so `v'' = 0`.
- `a -> s'(U) a`: the `(n-1)`-fold bracket of `a` with `y_1` has the coefficient `((n-1)(n-2)/2) s'^(n-2) s''` at `y_(n-1)`, so `s'' = 0`.

So there is no counterexample among these, in agreement with the lemma and with Cowling and Ottazzi.

*The proof, line by line.*
- Ranks: `ad(xa + y y_1)`, `x` not 0, has rank at least `n-2 >= 3`; `ad y_1` has the image spanned by `y_2` and `y_n`. Correct.
- Lines: at almost every point of almost every line the derivative in the direction `a` is a power of `a`. The image curve is horizontal, so it is a piece of a line. The limit argument for all lines is correct.
- `U o F` along `N`. `y_1^-t a^s y_1^t = exp(s(a + t y_2))`, since `[y_1,y_2] = 0` for `n >= 5`. For `i >= 2`, `y_i^-t a^s y_i^t = exp(s(a + t y_(i+1) - (t^2/2)[y_i,y_(i+1)]))` and `y_i^t a^-s y_i^-t = exp(-sa + st y_(i+1) + (s t^2/2)[y_i,y_(i+1)])`. The central terms are opposite, as claimed; each one alone is `x^2/(2s)` and diverges, so the symmetric word is really needed.
  For `n = 5`, `i = 2`: the factors are `exp(sa + st y_3 + (s t^2/2) y_5)` and `exp(-sa + st y_3 - (s t^2/2) y_5)`, and the product tends to `y_3^(2x)`. For `i = 3` there is no central term. The word contains `a^s`, `a^-s` once each and otherwise elements of `I`, so `U o F` changes by at most `2C|s|`. Correct.
- `V o F` along `y_2`. The vectors `(t_j^i)_i`, `i = 0, ..., n-2`, are independent for `n-1` different `t_j`, so the `s_j` exist. The sum of the logarithms of the `E_j` is `(x/R)(-R) y_2 = -x y_2`. In a palindromic product in a 2-step group the commutators cancel in pairs. So the product is `y_2^(-2x)` for every `R`, and `V o F` changes by `O(1/R)`. Correct. `[y_2,y_(n-2)] = -y_n` gives the center.
- (2) follows.
- Direction `y_2`. The Baker-Campbell-Hausdorff formula gives the exponent `rt y_2 + r^2 t y_3/2 + ...` and the central term `(t^2/2) (r^(n-2)/(n-2)!) y_n`. With `rt = x` the last is a constant times `x^2 r^(n-4)`, which tends to 0 because `n > 4`; for `n = 5` it is `x^2 r/12`. The same estimate holds for the image, as `r' -> 0` and `r't'` is bounded. So `w = lim r't'` exists and depends only on `x, U(p), V(p)`. The draft does not mention the central term; see remark 1.
- `omega` does not depend on `V`: correct, `[y_1,y_2] = 0`.
- `omega` does not depend on `U`: `y_2^-x a^r y_2^x = exp(ra + rx y_3 - (r x^2/2)[y_2,y_3])`. For `n = 5` the last term is `+(r x^2/2) y_5`, of size `|x|^(2/5)`; `y_3` gives `|x|^(1/3)`. The image has the `y_2`-coordinate `(omega' - omega) x`, so its size is at least a constant times `|x|^(1/2)`. As `2/5 < 1/2`, `omega' = omega`. Correct. This is the tightest inequality in the lemma, and it holds.
- End: `s'(U) v'(V) = omega` almost everywhere on the plane, `omega` not 0, so both are constant. Correct.

## 4. Existence of `Phi`, and the directions in which (b) holds

- `a, y_1` generate the limit algebra (3), since `[y_1,y_(n-1)] = y_n` survives. So the lemma on short products applies in the full groups, including the direction `y_n`.
- Lemma 2 of [R] for `Q_n`: the limit maps are the diagonal automorphisms, uniformly in the base point.
- Direction `a`: the coordinates `n_k`, `k < n`, are `O(S/T)`, and `n_n` is `O(S^n/(T^2 S^(n-2))) = O((S/T)^2)`.
- Direction `y_i`, `i <= n-1`: about `X T/S` pieces, each with error `o(S/T)` in `n_k`, `k < n`, and `o((S/T)^2)` in `n_n`. The rescaled brackets are bounded, so the ordered product converges to the solution of the equation in `exp N_h'`, which is not abelian. The rule `(nu a^u)(nu' a^u') = nu exp(exp(uN) log nu') a^(u+u')` is exact in the rescaled groups, with `N y_(n-1) = N y_n = 0`.
- `n_i` of `nu`, `i <= n-1`, is the integral of `Lambda`: brackets of `y_i, y_(i+1), ...` have only components with index larger than `i`. So the argument that `Lambda_i` is constant along the line stays valid.
- Equicontinuity uses only the directions `a` and `y_1`, so nothing about `y_n` is assumed.
- (4): with `r^n = T^2 S^(n-2)` the errors are `r/T = (S/T)^((n-2)/n)` and `r^2/(TS) = (T/S)^(4/n - 1)`, both tending to 0 for `n >= 5`. For `n = 5` the second is `(S/T)^(1/5)`. Correct. (b) is not claimed for `i = n`, and it is not used there.

## 5. Section 3 for n = 5, with all coordinates

Let `c = 1` for `l_{6,14}` and `c = 0` for `l_{6,16}`, `c'` the same for `H`. Then `e = 1`, and `D` multiplies `a, y_1, ..., y_5` by `S, T, TS, TS^2, TS^3, T^2 S^3`. The limit group `G'` has

`[a,y_1] = y_2`, `[a,y_2] = y_3`, `[a,y_3] = y_4`, `[y_1,y_2] = kappa c y_4`, `[y_1,y_4] = y_5`, `[y_2,y_3] = -y_5`, with `kappa = lim T/S^2`,

and `H'` the same with `c'`. The Jacobi identity holds. The words (5) are

- `y_2^x y_1^t = y_1^t y_2^x y_4^(-kappa c x t) y_5^(kappa c x t^2/2)`,
- `y_3^x y_1^t = y_1^t y_3^x`,
- `y_4^x y_1^t = y_1^t y_4^x y_5^(-xt)`,
- `y_5^x y_1^t = y_1^t y_5^x`.

In `H'`, along `y_1` the coordinates `(n_1, n_2, n_3)` have the derivative `Lambda_1 (1, u, u^2/2)`, along `y_2` it is `Lambda_2 (0, 1, u)`, along `y_3` it is `Lambda_3 (0, 0, 1)`, along `y_4` it is 0. Along `y_5`, `n_1` and `n_2` are fixed by (4), and about `n_3` and `u` nothing is known yet.

- *Step 1* (`i = 2, ..., 5`): uses only `n_1`. Gives `Lambda_1(q y_i^x) = Lambda_1(q)`.
- *Step 2* (`i = 3, 4, 5`): `n_2` in the last three words. The only additional letter is `y_5`, covered by (4). Gives `u(q y_i^x) = u(q)` for `i = 3, 4, 5`. For `i = 5` this is the information along the center that the displacement estimate cannot give.
- *Step 3*: `n_2` in the first word; the letters `y_4, y_5` do not change it. The bound `O(1 + |x|^(1/2))` holds, since `exp(-s ad y_1) y_2 = y_2 - s kappa c y_4 + (s^2/2) kappa c y_5` is in the commutator algebra and the change of `u` along unit pieces of `a` and `y_1` is bounded for all base points. So `Lambda_2(y_1^t) = Lambda_2(1)`, then `u(q y_2^x) = u(q)`.
- *Step 3'*: `y_1^t y_4^x y_1^-t y_4^-x = y_5^(xt)`. The first and third part change `n_3` by `+` and `-` `Lambda_1(q) int_0^t u(q y_1^s)^2/2 ds`. I checked `q y_1^t y_4^x y_1^-s = q y_1^(t-s) y_4^x y_5^(sx)`. The equality of the integrands uses Step 2 for `y_4` and `y_5`, the equality of the factors uses Step 1 for `y_4`. Both are proved before.
- *Step 4*: `n_3` in the first word. Left: `0 + Lambda_1 int u(y_1^s)^2/2`. Right: the same plus `Lambda_2(1) x u(y_1^t)`, and `y_4, y_5` give nothing, the latter by Step 3'. So `u(y_1^t) = 0`.
- *Step 5*: `a^s y_1^t a^-s = y_1^t r'` with `r'` in the exponential of the span of `y_2, ..., y_5`. `n_1` gives `Lambda_1(a^s) = Lambda_1(1)`, `U` gives `lambda(a^s y_1^t) = lambda(1)`. So both are constant, and `Phi` is a homomorphism on words in `a^x, y_1^x`, hence on `G'`.

*Order of the arguments.* `u` and `Lambda_1` are never used as constant in a direction before this is proved. The dependencies are: (4) and (b) -> Step 1 -> Step 2 -> Step 3 -> Step 3' -> Step 4 -> Step 5. Every step is proved for all base points before it is used at another one. For `n >= 7` the coordinate `n_3` along `y_n` could also be treated as in (4), since `6 <= n`; for `n = 5` Step 3' is necessary.

## 6. Conclusion for the pair, in both orders

`u(y_1^t) = 0` contradicts `|u(y_1^t)| >= 1/2`, so `S_m = T_m^(1/(e+1))` for large `m` and `kappa = 1`. The homomorphism has `y_2 -> lambda mu y_2`, `y_3 -> lambda^2 mu y_3`, `y_4 -> lambda^3 mu y_4`, `y_5 -> lambda^3 mu^2 y_5`. From `[y_1,y_2]`: `c lambda^3 mu = c' lambda mu^2`, that is `c = lambda^-2 mu c'`, which is the formula of the draft with `e = 1`. The other brackets give no condition.
- `G = l_{6,16}`, `H = l_{6,14}`: `0 = lambda^-2 mu`, impossible.
- `G = l_{6,14}`, `H = l_{6,16}`: `1 = 0`, impossible.

In both cases `e` is the minimum of `infinity` and 1, so the scales are chosen in the same way. The general case follows as in [R5].

## 7. Statements around the theorem

- The brackets of `l_{6,14}` and `l_{6,16}` and the bounds `n^5`, `n^6` agree with Table 4 of arXiv:2008.01211, which I looked up.
- "The real cohomology rings are isomorphic" is only quoted in the draft. I checked it by hand: both algebras have the Betti numbers 1, 2, 2, 2, 2, 2, 1. The products of `H^1` with `H^1`, of `H^1` with `H^2` and of `H^2` with `H^2` are 0 in both. By Poincare duality all other products are then determined, up to the choice of a basis. So the rings are isomorphic.
- The result of Cowling and Ottazzi is quoted correctly (abstract of arXiv:1408.1778).
- I did not make a systematic search for earlier proofs. One web search showed none.

## 8. The two weakest points (both hold)

1. Lemma 1, "`omega` does not depend on `U`" for `n = 5`: it depends on `2/5 < 1/2`.
2. The direction `y_n` for `n = 5`: (4) reaches only `n_1` and `n_2`, and `n_3` depends completely on Step 3' and on its place after Steps 1 and 2.

## 9. Remarks on the wording (no effect on the verdict)

1. Section 1, "The direction `y_2`": say that the central term of the product is a constant times `t^2 r^(n-2) = x^2 r^(n-4)` and tends to 0 because `n > 4`, and that the same holds for the image. This is the only place in the lemma where a Baker-Campbell-Hausdorff term is passed over in silence.
2. Section 0: "let `y_n` span the last term" does not yet give `d_(1,n-1) = 1`. Better: put `y_n = [y_1,y_(n-1)]`.
3. Section 0: in `G` the class of `a` is fixed up to a factor, while in [R0] it is only fixed modulo `y_1`. One line should say that `e` and the class of `psi` do not depend on this choice, by the remark after the theorem for the cone `L_(n-1)`.
4. The name "Lemma 1" is used for the short products of [R] and for the new lemma. A different name for the new one would help in Section 2.
5. Section 2 could say why (b) is not claimed for `i = n` (about `(T/S)^2` pieces). This tells the reader why (4) and Step 3' are there.
6. End of the proof of Lemma 1: say that `s` and `v` are bilipschitz because the same holds for the inverse of `F`.

## Note by the prover

After this review the text was changed only as the referees asked: the wording remarks were followed (definition of `y_n`, the central term in the limit for `y_2`, the reference in Section 4). The referee has not read these changes.

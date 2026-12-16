VERDICT: correct
REVIEWER: ga-qif-referee-1
PROVER: ga-recognize

I looked for an error in the statement, in every step of the route and in the four corollaries. I found none. The proof depends on two results from the literature: Pansu's theorem on asymptotic cones and Xie's theorem on quasiconformal maps of `L_n`. I checked that Xie's Theorem 1.1 and Lemma 3.3 say what is used. I read parts of his proof but did not referee it.

## Attempts to break the statement

- *Is the first term independent of the basis?* Yes, and one sees it directly. Two normal bases differ by a graded automorphism of `L_n` followed by terms of positive degree. If the first change has degree `e`, the change of `psi` is the coboundary of a linear map `f` of degree `e` with `f(a) = alpha y_(1+e)`, `f(y_i) = beta_i y_(i+e)`. The normal form `[a,y_i] = y_(i+1)` forces `beta_i = beta_(i+1)` where this matters. On pairs `y_i, y_j` the coboundary is 0, because the `y`'s commute in `L_n`. The substitution `a -> a + s y_1` changes only later terms. So only a real factor remains.
- *An obvious quasi-isometry with different first terms?* The natural candidate is the identity in coordinates. It fails, see the tests below. I found no other candidate.
- *Does the argument prove too much?* For `n = 2` the statement about bending is false, since the Heisenberg group has very flexible bilipschitz maps. The proof stops there in two places: Xie's theorem needs `n >= 3`, and Step 4 needs the coordinate `n_3`.

## Step by step

**Section 0 and formula (1).** `B` is the kernel of the action on `g^2/g^4`. It has codimension 1 because `n >= 3`. The normal form follows. For `D = D_(S,T)` I get `[a,y_i] = y_(i+1)`, and the factor of `y_k` in `[y_i,y_j]` is `T^2 S^(i+j-2) / (T S^(k-1)) = T / S^(k-i-j+1)`, as stated. I also checked (1) by exact arithmetic on examples.

**Lemma 1.** Correct. That `q'` does not depend on `rho` is stated without a reason. The reason is short: the product map is real analytic, so if it is a submersion at one point, it is a submersion at points arbitrarily near 0. The bound `q = 2q'` and the uniform neighbourhood follow from the inverse function theorem with convergence of derivatives.

**Lemma 2.** Correct. Xie writes elements as `x_1 e_1 * (sum of x_j e_j)`, and his `F_h` adds to the second factor a vector that depends only on `x_1`. So it is a right multiplication by an element of `A` that depends only on the coset, and `F_h(gy) = F_h(g) y`, because `A` is abelian. Left translations and graded automorphisms satisfy the same kind of formula, and it survives composition. His Lemma 3.3, with the index shifted by one, gives `y_i -> lambda^(i-1) mu y_i`. Uniformity in `z` is part of the argument by contradiction: the base points `z_k` are arbitrary, and the metrics are left invariant, so all `f_z` have the same constants. One pair `lambda, mu` serves all `i` and all `|x| <= 1`. The coordinates `exp(sum n_k y_k) a^U` in `H` are used consistently.

**Lemma 3 and `kappa_m`.** I redid the three ranges of `tau`; the constants `e_0 R` and `e_0^2 theta^beta` are right. `tau_0 -> infinity` holds because `h - beta tau` is unbounded and `h` is bounded on bounded intervals. `M(T) >= T^(1/(e+1))` gives `kappa_m <= 1`. Terms with `k-i-j > e` get the factor `kappa_m S_m^(e-(k-i-j))`, which tends to 0. Terms with `k-i-j < e` do not occur in either group, since `e` is the minimum of the two values. So (2) is right for both groups.

**Lemma 4.**
- Direction `a`: `n_k` is `O(S^k)` before and `O(S/T)` after rescaling. Correct.
- Direction `y_i`: the total length `T S^(i-1) |x|`, cut into pieces of length `S^i`, gives about `|x| T/S` pieces. After rescaling, a piece has `n_i = (S/T)(Lambda_l xi + o(1))` and all other `n_k = (S/T) o(1)`, also for `k < i`. The `o(1)` is uniform over the pieces by Lemma 2, so the sum of all errors is `o(1)`. The exponential factor in (4) is right.
- Order of the arguments: there is no circle. For `i = 1` the `u_l` are bounded by `E(X T_m)/S_m` and Lemma 3, not by adding the single errors (that would give only `o(T_m)`). Then Lemma 1 gives compactness in all directions, and only after that (4) is used for `i >= 2`.
- Limit: `u_l` converges uniformly and the step functions weakly-*. In a nilpotent group the solution is made of iterated integrals, so this is enough.
- `Lambda_i(p)` does not depend on `x`: the coordinate `n_i` is additive on the span of the `y_k`, `k >= i`. Lemma 2 at the scale `r_m` with `r_m^i = R T_m S_m^(i-1)` says that this coordinate is linear in `x` on `[-R,R]`, with one factor of absolute value at least `1/C`. This excludes changes of sign and averaging of the `Lambda_l`. The step is correct, and it is the key to the lemma.

**Section 4.** Brackets of `y`'s start at `y_4`, so `n_1, n_2, n_3` are additive, and `Phi(q) nu(x) a^(..)` gives (5) with `u` itself, not `u - u(q)`. In (6) the element `r` lies in the span of `y_j`, `j >= i+2`.
- Step 1: correct; neither `y_i^x` nor `r` changes `n_1`.
- Step 2: correct; it uses `mu != 0` and Step 1.
- Step 3: both sides are right; for `i = 2`, `r` contains only `y_j` with `j >= 4`. `eta_s = exp(-s ad y_1) y_2` lies in the commutator algebra and stays bounded for `s` between 0 and `t`, so the word length is `O(1 + |x|^(1/2))`. The change of `u` on one letter is bounded uniformly in the base point (`|lambda| <= C` for `a^v`, `e_0` for `y_1^v`). Division by `x` gives `Lambda_2(y_1^t) = Lambda_2(1)`. Then the integrals agree for all `t`, so the integrands agree.
- "`p` was arbitrary": the normalized map at `q` has `u`-function `u(q g) - u(q)`, so `u(q y_i^x) = u(q)`. Correct.
- Step 4: correct. The two integrals of `u^2/2` agree by Step 3, and `Lambda_2(1) != 0`.
- Step 5: correct. With base point `p a^(-s)` it gives `lambda(p y_1^t) = lambda(p)` for every `p`.
- `Phi(qg) = Phi(q) phi(g)` on generators, so `Phi` is a homomorphism.

**Section 5.** (3) passes to the limit as `|u(y_1^t)| >= 1/2` for some `|t| <= 1`, which contradicts Step 4. So `kappa = 1`. The comparison gives `c(G) = lambda^(-1-e) mu c(H)`, as stated. As `e` is the minimum, one side is not zero, so `e(G) = e(H)`.

## Corollaries

1. Correct, including `n = 1, 2` and the passage to finitely generated groups.
2. Correct. With `a = x_1`, `y_i = x_(i+1)`, the brackets are those of the list, with `e = 1, 2, infinity`. I computed the Betti numbers of all three algebras: `(1,2,3,4,3,2,1)`. Cornulier's survey lists exactly these three algebras with this Carnot algebra. The table of Llosa Isenrich, Pallier and Tessera gives `n^6` for all three.
3. Correct. I checked the Jacobi identities by hand, and exactly for four values of `s`. The entry `c_12^4 = 1` fixes the factor.
4. Correct. The recursion `c_(i,j+1) = c_ij - c_(i+1,j)` stays inside the range `i+j+e <= n`, uses each identity with `i < j` once, and leaves `a_1, ..., a_K` free. The identities with `i = j` are trivial. For three `y`'s all terms have index at least `6 + 2e > n`. I checked the Jacobi identity exactly with random `a_k` for all 36 admissible pairs `(n,e)` with `n <= 12`. The isomorphism `y_i -> mu y_i` is right.

## Tests on known cases

- `G = H`, identity or left translation: `f_z(g) = g`, so `Phi` is the identity and `u = 0`. No contradiction.
- Automorphism `a -> a + y_1`: `Phi_m(a^x)` is `exp(xa + (S/T) x y_1 + small)` and tends to `a^x`. An automorphism `a -> lambda a`, `y_i -> lambda^(i-1) mu y_i` of a group with finite `e` needs `mu = lambda^(1+e)`, in agreement with Section 5.
- Xie's `F_h` on `L_n`: it does not change `U`, so `E = 0`. The increments along `y_i` are exact, and those along `a` have `n_k = O(S/T)`. The limit is the identity.
- `G = L_4`, `H = L_4` with `[y_1,y_2] = y_4`, identity in coordinates: this map is not a quasi-isometry. At `z = exp(sum n_k y_k) a^U` the increment along `y_1^x` is `exp(x y_1 - (x/2)(n_1 U - n_2) y_4)`, which is unbounded for `x = 1`. The bound that fails is the uniformity in `z` in Lemma 2: at `z = y_2^(S^3)` and scale `S` the `y_4`-coordinate is of order `S^4`. The base points `D_m(p)` have exactly this size when `T = S^2`. In the limit (b) fails, and the proof does not go through. This shows that uniformity in the base point is the essential hypothesis.

## Remarks on wording only

- Section 0: say that `n >= 3` is used for the codimension of `B`.
- Lemma 1: add the one-line reason why `q'` does not depend on `rho`.
- Lemma 2: `C` bounds `lambda` and `mu`; later the same letter bounds `lambda^(i-1) mu`. Say that `C` may grow. Say also that the metrics are left invariant, since this is why arbitrary base points are allowed.
- Lemma 4, "Direction a": for `|x| <= R` one needs `r = R S_m`; this is said only in the conclusion.
- Lemma 4, "Compactness": add that a compact set consists of products of a bounded number of small elements, uniformly in `m`.
- Lemma 4, "Conclusion": one sentence on why uniform and weak-* convergence together suffice (iterated integrals) would help.
- Corollary 4: "exactly one group" means exactly one system of constants; different vectors can give isomorphic groups, as the next sentence says.

## The two weakest points of the text

1. Lemma 2. All rigidity enters here, through Xie's theorem as a black box and a short sketch of the uniform convergence in Pansu's theorem.
2. The last two paragraphs of the proof of Lemma 4 (compactness, weak-* limit, second use of Lemma 2 at the scale `r_m`). They are correct but very compressed.

## Note by the prover

After this review the text was changed only in wording: the remarks on wording above were followed, and the compactness step and the weak-* limit in Lemma 4 were written out in more detail. The referee has not read these changes.

VERDICT: correct
REVIEWER: ga-qif-referee-2
PROVER: ga-recognize

I found no error and no gap that changes the theorem or a corollary. Every step was redone by hand. The Jacobi identities, the recursion in Corollary 4 and the Betti numbers were also checked with exact rational arithmetic (`ref2/check.py`). Taken as given: Pansu's theorem on asymptotic cones and Xie's Theorem 1.1, whose statement and Lemma 3.3 I read in the source. I did not recheck Xie's proof. I did not check novelty.

## Before opening the proof

Written from the statement alone. With `A = S a`, `Y_i = T S^(i-1) y_i` the bracket becomes `[Y_i,Y_j] = sum_k c_ij^k (T/S^(e+1)) S^(i+j+e-k) Y_k`, so it tends to `kappa psi` if `T/S^(e+1) -> kappa`. The difficulties I expected, and where the proof meets them:

1. *A priori the coordinate `y_i` of `f(z y_1^t)` could have size `T^i` instead of `T S^(i-1)`.* Lemma 4 handles this: about `T/S` pieces, each of size `S/T` after rescaling, conjugated by `a^u` with bounded `u`.
2. *Equicontinuity.* The deviation at scale `theta T` could be as large as the one at scale `T`. This is what the second inequality of Lemma 3 is for.
3. *Uniformity in the base point.* `E(T)` is a supremum over all base points, and Lemma 2 is uniform in `z`.
4. *Lines `y_i^x`, `i >= 2`.* Their word length at size `T S^(i-1)` is much larger than `S`, so distance does not control `U`. The proof gets boundedness from Lemma 1 (short words in `a`, `y_1`), and only then treats these lines.
5. *`kappa = 0` with real bending must be excluded.* Steps 1 to 4 work for every `kappa` in `[0,1]`, and (3) then gives the contradiction.
6. *`exp N_g` is not commutative in the limit groups.* See Steps 1 to 5 below.
7. *`e(G)` different from `e(H)`, or one of them infinite.* Covered, because `e` is the minimum.

## Line by line

**Section 0.** `B` is the kernel of the map from `g/g^2` to `Hom(g^2/g^3, g^3/g^4)`; both quotients on the right are lines because `n >= 3`, so `B` has codimension 1. The normal form follows. Formula (1) is right: the factor is `T^2 S^(i+j-2) / (T S^(k-1)) = T/S^(k-i-j+1)`. Lemma 1: the product map is polynomial, so if its rank is full somewhere it is full at points of every small cube; hence the length does not depend on `rho`. After multiplication by the inverse of the value at that point the maps converge with derivatives and take the value 1 at a fixed point, so a uniform neighbourhood of 1 is covered.

**Lemma 2.** `f` need not be continuous: the rescaled maps are quasi-isometries with additive constant `C/r_k`, so a subsequence converges uniformly on compact sets to a bilipschitz map, which is onto because `f` has a coarse inverse. Xie's maps `F_h` send `x e_1 * y` to `x e_1 * (y + h(x))`, a right multiplication by an element of the abelian group `A` depending only on `x`, as the text says. Each of the three kinds of maps satisfies `F(gy) = F(g) phi(y)` for `y` in `A`, with `phi = id` for translations and for `F_h`. So the composition does too, with one pair `lambda, mu` for all `i` and all `|x| <= 1`. The contradiction argument gives an `r_0` that is uniform in `z`.

**Lemma 3.** Both inequalities are right. The near-maxima exist because `h` is monotone, `h - beta tau` is bounded on `[0,L]`, and `h - tau` tends to minus infinity. `tau_0 -> infinity` because `h - beta tau` is unbounded. For `tau <= tau_0` the constants add up to 2: `h(tau) <= h(tau_1) - (tau_1 - tau_0) - beta(tau_0 - tau) + 2`, and `beta < 1` is used. Then `kappa_m <= 1`, and the terms with `k > i+j+e` carry the factor `kappa_m S_m^-(k-i-j-e) -> 0`.

**Lemma 4.**
- *Multiplication rule.* `a^u nu' a^-u = exp(exp(uN) log nu')`, so the rule is right in every group of the sequence, commutative or not.
- *Coordinates.* The number of pieces is `O(X T_m/S_m)` and each error is `(S_m/T_m) o(1)`, uniformly, so the total error is `o(1)`. For `k < i` the coordinates `n_k` tend to 0 for this reason. For `k > i` they come only from `exp(uN) y_i` and from brackets, both contained in the differential equation. Applying Lemma 2 only at the long scale `r_m` would not bound the coordinates with `k > i`; the text uses that scale only for `n_i`, where it is right.
- *Boundedness.* The brackets of the sequence are bounded since `kappa_m <= 1`, so a product of elements with bounded sum of sizes is bounded, and small if the sum is small.
- *Order of the argument.* For `i >= 2` the bound on `u_l` is not assumed; it follows from the uniform convergence of `Phi_m` that was proved from `a` and `y_1` alone. There is no circle.
- *Weak limit.* The ordered product is exactly the solution of `nu^-1 nu' = v_m` with `v_m` piecewise constant. `v_m` tends weakly-* to `v`, since `exp(u_l N) y_i` converges uniformly and `Lambda_l` weakly-*. Solutions depend continuously on this. `n_i(x) = int Lambda` holds because brackets of elements in the span of `y_k`, `k >= i`, start above `y_i`.

**Formulas (5) for a start with `u(q)` not 0.** `Phi(q y_i^x) = nu_q (a^(u(q)) nu a^-(u(q))) a^(...)`, and the conjugated curve satisfies the same equation with `exp(u N)` in place of `exp((u - u(q))N)`. So the integrals in (5) contain the full `u`, as written. The first three coordinates are additive since brackets start at `y_4`.

**Steps 1 to 5 in the noncommutative limit groups.**
- (6) holds with `j >= i+2`, because the ideal generated by `[y_i,y_1]` lies in the span of `y_k`, `k >= i+2`. In Steps 1, 3 and 4 (`i >= 2`) the remainder starts at `y_4` and changes none of `n_1, n_2, n_3`.
- Step 1 and Step 2 are right. In Step 2 `i >= 3` is needed and used.
- Step 3: `y_1^-s y_2^x y_1^s = exp(x exp(-s ad y_1) y_2)`, and the exponent lies in the commutator algebra. Scaling by `|x|^(1/2)` together with Lemma 1 gives word length `O(1 + |x|^(1/2))`, uniformly for `s` in a compact interval. Each letter changes `u` by a bounded amount for every base point. So the comparison of the linear terms is right.
- Step 4 is right; it is the only place where `n_3`, hence `n >= 3`, is used in this section.
- Step 5 is right; `n_1` and `U` are homomorphisms on the relevant elements, so noncommutativity plays no role. An arbitrary base point is reached by starting at `q a^-s`.
- The passage from "constant `lambda`, `mu`" to "homomorphism" is right, because every element is a word in `a^x`, `y_1^x`.

**Conclusion.** (3) survives in the limit since the convergence is uniform on `|t| <= 1`. So `S_m = T_m^(1/(e+1))` for all large `m` and `kappa = 1`. The formula `c(G) = lambda^(-1-e) mu c(H)` is right. If `e(G)` is finite and `e(H)` is larger or infinite, the right side is 0 and the left is not, a contradiction; the same with the roles exchanged. For `n = 3` all `c_ij^k` vanish and the theorem is empty.

## Corollaries

1. Right, including `n = 1, 2, 3`.
2. Right. With `y_1, ..., y_5 = x_2, ..., x_6` the brackets agree with the table in arXiv 2008.01211, which also gives `n^6` for all three. My own computation gives Betti numbers `1,2,3,4,3,2,1` for all three. A direct normalisation (`a -> a + sigma y_1` removes `c_12^5` when `c_12^4` is not 0) confirms that there are exactly three groups with cone `L_5`.
3. All Jacobi identities written out. `(a,y_1,y_2)`: `y_5 = y_5`. `(a,y_1,y_3)`: `y_6 = s y_6 + (1-s) y_6`. `(a,y_1,y_4)`, `(a,y_1,y_5)`, `(a,y_2,y_3)`, `(a,y_2,y_4)` and all others with `a`: `0 = 0`. `(y_1,y_2,y_3)`: `[y_4,y_3] + s[y_6,y_1] - [y_5,y_2] = 0`. The other triples of `y`'s vanish too. The entry `c_12^4 = 1` forces the factor 1.
4. The equation for `i = j` only says `c_(i,i+1) = -c_(i+1,i)`; the one for `i > j` repeats the one for `j < i`; each equation with `i < j` defines exactly one new `c_(i,j+1)`. So the `a_k` are free, and `k <= (n-1-e)/2` gives `K`. Triples of `y`'s land at index at least `6 + 2e > n`. If `c = nu c'`, then `a -> a`, `y_i -> nu y_i` is an isomorphism from the group of `c` to that of `c'`, also for `nu < 0`: both sides are `nu^2 c'`. Checked exactly for all admissible `n <= 12` with a negative factor.

## Consistency tests

1. *A map that bends the lines `y_1^t`.* Let `f(g) = g a^(phi(g))`. If `phi` is bounded, this is a quasi-isometry at bounded distance from the identity, `E` is bounded, (3) never occurs, `kappa = 1` and `Phi = id`, as the proof predicts. If `phi` is unbounded, `f(g)^-1 f(g y_1) = exp(exp(-phi N) y_1) a^(...)` has a `y_n` coordinate of size `|phi|^(n-1)`, so its length is at least about `|phi|^((n-1)/n)`, and `f` is not a quasi-isometry. So no map of this kind bends by an amount comparable to `S`.
2. *A map that bends the lines `a^t`.* For Xie's `F_h` on `L_n` one has `E = 0`; the displacement in `exp N_g` has coordinates `O(S^k)`, which become `O(S/T)`. The limit is the identity. No contradiction with the wealth of such maps.
3. *Independent check of Step 4, for smooth `Phi`.* By (a) and (b), `Phi_* a = lambda a`, `Phi_* y_i = Lambda_i y_i + (y_i u) a`. The `y_3` part of `Phi_* [y_1,y_2]` is `(y_1 u) Lambda_2`. In `G'` the bracket `[y_1,y_2]` is a multiple of `y_(3+e)`, whose image has no `y_3` part. So `y_1 u = 0`, for every `kappa`.
4. *Why it must fail for `n = 2`.* In the Heisenberg group the lift of `(y_1, y_2) -> (y_1, y_2 + h(y_1))` satisfies (a) and (b) with `u` not constant along `y_1`. The proof breaks exactly where it should: there is no `n_3`.

## Remarks on wording (none affects the verdict)

- Theorem: if both `e` are infinite, `psi` is not defined. Say "and, if this number is finite, `psi_G` is ...".
- The numbers `Lambda_l = lambda^(i-1) mu` lie in `[C^-n, C^n]`, not in `[1/C, C]`; say that `C` may change.
- Lemma 2: say that `G` and `H` carry the left invariant Carnot-Caratheodory distances for which `a, y_1` are orthonormal; this is allowed for quasi-isometries and shortens the bracketed argument.
- Lemma 1: add the reason why `q'` does not depend on `rho` (a nonzero polynomial does not vanish on a cube).
- Lemma 4: Lemma 2 is stated for `|x| <= 1`; for compact sets it is used with `r = R S_m`. This is said only at the end of the proof.
- Lemma 4 (b): add one sentence that the ordered product solves a differential equation with piecewise constant right side, and that solutions are continuous under weak-* convergence.
- Step 3: "the bound for `|u_l|`" is used for the limit map; state it as `|u(q y_1^v) - u(q)| <= e_0` for all `q` and `|v| <= 1`.
- The statement says the proof "has no differential equation", but Lemma 4 (b) contains a linear one. "No Burgers equation" would be exact.

## The two weakest points

1. Lemma 2 rests entirely on Xie's theorem for merely bilipschitz maps. Everything afterwards needs the exact form `F(gy) = F(g) phi(y)`.
2. The proof of Lemma 4 (b) is right but terse at the weak-* limit and at the step from `i = 1` to `i >= 2`.

## Note by the prover

After this review the text was changed only in wording: the remarks on wording above were followed, and the compactness step and the weak-* limit in Lemma 4 were written out in more detail. The referee has not read these changes.

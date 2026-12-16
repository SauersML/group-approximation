VERDICT: correct
REVIEWER: ga-qi6-referee-1
PROVER: ga-recognize

Refereed: `ga-qi6/out/q-claim.md` and `ga-qi6/out/q-route.md`. The earlier route `ga-qif/out/route.md`, called [R], was taken as correct, but every "as in [R]" was redone in the new situation. Everything was checked by hand; no program was run. I looked for an error and found none, and no gap that needs a new idea. A few one-line additions are listed under "Wording".

## Section 0

- `[a,y_(n-1)]` lies in `g^n`, `g^(n+1) = 0`, and its class in degree `n` is the bracket of the classes, which is 0 in `Q_n`. So it is 0 exactly, not only up to later terms. This needs the class of `a` to be the right one, which is how `a` is chosen. The same argument gives `d_(i,n-i) = (-1)^(i+1)` exactly, `[y_i,y_j] = 0` for `i+j > n`, and only later terms for `i+j < n`.
- Signs: for odd `n` the rule `[y_i,y_(n-i)] = (-1)^(i+1) y_n` is antisymmetric, and `ad(a)` is a derivation.
- Center: if `ua + sum n_k y_k` commutes with `a`, then `n_k = 0` for `k <= n-2`. If it commutes with `y_1`, then `u y_2 - n_(n-1) y_n = 0`. So the center is `Ry_n`. The quotient is in the normal form of [R0] for `L_(n-1)`, and `n-1 >= 4`.
- Exponents in (1): for `y_k`, `k <= n-1`, the factor is `T^2 S^(i+j-2) / (T S^(k-1)) = T / S^(k-i-j+1)`. For `y_n` it is `T^2 S^(i+j-2) / (T^2 S^(n-2)) = S^(i+j-n)`. Both are as stated. With `S = T = r` one gets the usual dilation, and all correction terms are `O(1/r)`.

## Section 1 (bilipschitz maps of Q_n)

- *Graded automorphisms.* `ad y_1` has rank 2 (image spanned by `y_2` and `y_n`). For `x` not 0 the rank of `ad(xa + y y_1)` is at least `n-2 >= 3`. So `R y_1` is preserved. The image of `[a,y_(n-1)] = 0` is `tau lambda^(n-2) mu y_n`, so `tau = 0`.
- *Lines.* The curve `F(p a^t)` is Lipschitz, and at almost every `t` its derivative is a multiple of `a`. So `V` is constant on it and it stays in a coset of `a^R`. Haar measure splits along the flow `p -> p a^t`, so Fubini applies. The same holds for `y_1`.
- *The subgroup I.* `y_1^-t a^s y_1^t = exp(s(a + t y_2))` exactly, because `[y_1,y_2] = 0`. For `2 <= i <= n-2`: `y_i^-t a^s y_i^t = exp(s a + st y_(i+1) - (st^2/2)[y_i,y_(i+1)])`, and the second factor is `exp(-s a + st y_(i+1) + (st^2/2)[y_i,y_(i+1)])`. The central terms are not small (for `n = 5`, `i = 2` they grow like `xt`), but they are exactly opposite, so they cancel before the limit is taken. The limit is `y_(i+1)^(2x)`. Each of the two factors changes `U o F` by at most `C|s|`. Correct for `n = 5` and for `n > 5`.
- *The subgroup J.* The moment conditions are `n-1` linear conditions on the `s_j`; with `n-1` different `t_j` the Vandermonde matrix solves them. The condition for `i = 0` removes `y_1`, those for `i = 2, ..., n-2` remove `y_3, ..., y_(n-1)`, and `i = 1` gives `-x y_2`, doubled. Palindromes: the commutators inside the first half and inside the second half cancel, and the cross term is `[sum X_j, sum X_j] = 0`. So there is no term in `y_n`. Each factor changes `V o F` by at most `C|x s_j|/R`. Finally `[y_2,y_(n-2)] = -y_n`, so `J` is the whole kernel of `V`.
- *The direction y_2.* The logarithm of `a^r y_1^t a^-r y_1^-t` is `tr y_2 + tr^2 y_3/2 + ... + (t^2 r^(n-2) / (2 (n-2)!)) y_n`. With `rt = x` the last coefficient is a constant times `x^2 r^(n-4)`, which tends to 0 because `n > 4`. The same bound holds for `r', t'`, since `|r'| <= C|r|` and `|t'| <= C|t|`. So the limit exists on both sides.
- *omega does not depend on V.* Uses only `[y_1,y_2] = 0` and (2). Correct.
- *omega does not depend on U.* `y_2^-x a^r y_2^x = exp(r(a + x y_3 - (x^2/2)[y_2,y_3]))`, as stated. For fixed `r` its length is `O(|x|^(1/3))` for `n > 5` and `O(|x|^(2/5))` for `n = 5`. In the image the coordinate `n_2` is `(omega' - omega)x`, and the length is at least a constant times `|n_2|^(1/2)` by homogeneity. As `2/5 < 1/2`, `omega' = omega`.
- *End.* `s'(U) v'(V) = omega` almost everywhere, so both factors are constant. Correct.

The proof uses `n > 4` and `[y_1,y_2] = 0`, so it does not say anything false about `n = 3`, where the analogous algebra is `L_3` and has many more bilipschitz maps.

## Section 2

- Short products: `y_n = [y_1,y_(n-1)]` holds in both kinds of limit groups, so `a` and `y_1` generate.
- New Lemma 2: the limit is a bilipschitz map of `Q_n` fixing 1, so it is `a -> lambda a`, `y_i -> lambda^(i-1) mu y_i`, `y_n -> lambda^(n-2) mu^2 y_n`. The compactness argument is the one in [R].
- The limit bracket (3): correct. Terms `c_ij^k` with `k-i-j > e` vanish because `T_m <= S_m^(e+1)`.
- Lemma 4 in the directions `y_i`, `i <= n-1`: a displacement of length `S_m` contributes `o(S_m^n)` to `n_n`, which becomes `o((S_m/T_m)^2)`. There are `O(T_m/S_m)` pieces, so the sum tends to 0. In the direction `a` the coordinate `n_n` is also `o((S_m/T_m)^2)`. In the direction `y_i` the coordinate `n_i` is still additive, since brackets among `y_j`, `j >= i`, start later.
- Statement (4): with `r^n = T^2 S^(n-2)` one has `r <= T` for large `m`, and `r^2/(TS) = (T/S)^(4/n-1)`, which tends to 0 exactly because `n > 4`. The formula `n_2 + n_2' + u n_1'` is right. For `n_3` the same computation gives `(T/S)^(6/n-1)`, which is not bounded for `n = 5`. So (4) cannot be extended to `n_3` in this way, and Step 3' is really needed.

## Section 3

- (5): in `G'` the ideal generated by `[y_i,y_1]` is spanned by some `y_j` with `j >= i+2` and `y_n`. Correct.
- Steps 1 and 2 use only [R4](5) for `i <= n-1`, statement (4) and, in Step 2, Step 1. Nothing from later steps is used.
- Step 3: `y_1^-s y_2^x y_1^s = exp(x eta_s)` with `eta_s` in the commutator algebra, so the length is `O(|x|^(1/2))` also with the new direction `y_n`. The rest is as in [R].
- Step 3', line by line. `y_1^t y_(n-1)^x y_1^-t y_(n-1)^-x = y_n^(tx)` since `[y_1,y_(n-1)] = y_n` in `G'`. The parts along `y_(n-1)` do not change `n_3`, as `n-1 >= 4`. The third part changes `n_3` by `Lambda_1(q')` times the integral from 0 to `-t` of `u^2/2`, that is by `-Lambda_1(q') int_0^t u(q' y_1^(-s))^2/2 ds`. Next, `q' y_1^(-s) = q y_1^(t-s) (y_1^s y_(n-1)^x y_1^-s) = q y_1^(t-s) y_(n-1)^x y_n^(sx)`; the sign is right. `u` is constant along `y_(n-1)` and `y_n` by Steps 1 to 3 at arbitrary base points, `Lambda_1` along `y_(n-1)` by Step 1 and along `y_1` by (b). With `t-s` as new variable the two changes are opposite. Since `t` and `x` are arbitrary, the whole line is covered.
- Step 4: on the left `n_3` changes by `Lambda_2(1) int u(y_2^s) ds = 0` and then by `mu int u(y_1^s)^2/2`; on the right by the same integral and by `Lambda_2(1) x u(y_1^t)`. The rest `r` contributes nothing, by [R4](5) and Step 3'. So `u(y_1^t) = 0`.
- Step 5 and the conclusion that `Phi` is a homomorphism: correct. `r'` may contain `y_n`, which changes neither `n_1` (4) nor `u` (Step 2).

## Section 4 and the corollary

- For `i+j+e <= n-1` one has `i+j < n`, so `d'_ij = 0` and the comparison of coefficients is clean. It gives `c(G) = lambda^(-1-e) mu c(H)`, with one factor for all `i, j`.
- The brackets agree with Table 4 of https://arxiv.org/abs/2008.01211: `L_{6,16}`: 12 = 3, 13 = 4, 14 = 5, 25 = 43 = 6; `L_{6,14}`: 12 = 3, 13 = 4, 14 = 23 = 5, 25 = 43 = 6. With `a = x_1`, `y_i = x_(i+1)`: `[y_1,y_4] = y_5`, `[y_2,y_3] = -y_5`, as in `Q_5`. The Jacobi identity holds for `[y_1,y_2] = y_4`. The quotients by the centers are `L_4` (`e` infinite) and `l_{5,6}` (`e = 1`). So the corollary follows.
- Side remarks in the claim. The same table gives only `n^5 <= Dehn function <= n^6` for both groups, as the claim says. I also compared the real cohomology rings by hand with the Gysin sequence over the 5-dimensional quotients. In both cases the Betti numbers are 1, 2, 2, 2, 2, 2, 1 and all products not forced by Poincare duality vanish, so the rings are isomorphic, as the claim says. I did not search for earlier proofs.

## Consistency tests

- `G = H`, `f` the identity or a left translation: `E = 0`, so `S_m = T_m^(1/(e+1))`, `kappa = 1`, `Phi` is the identity, the factor is 1. No contradiction.
- Automorphisms: for `l_{6,14}` the map `a -> lambda a`, `y_1 -> mu y_1` is an automorphism only if `mu = lambda^2`, and then the factor `lambda^(-2) mu` is 1. Consistent.
- The coordinate identity from `Q_5` to `l_{6,14}`. Take `z = y_1^Z`, `g = y_2`. In `Q_5` the points `z` and `zg` have a fixed distance. In `l_{6,14}` one gets `f(z)^-1 f(zg) = exp(y_2 - (Z/2) y_4 + (Z^2/6) y_5)`, which is unbounded. So the map is not a quasi-isometry: the hypothesis fails, and the place in the proof is the uniformity in `z` in Lemma 2. In the limit it shows as a failure of (b): at `p = y_2^z` the increment along `y_1^x` has the additional term `kappa (zx/2) y_4`. The proof does not wrongly exclude or include this map.

## The two places with the least room

1. Lemma 1, independence of `omega` of `U`, together with the limit for `y_2`: for `n = 5` the margins are `2/5 < 1/2` and `n > 4`. They hold.
2. Statement (4) with Step 3': the coordinate `n_3` along `y_n` is not controlled by scaling for `n = 5`, only by the closed path. The path argument is right, but the proof stands or falls with it.

## Wording (no effect on the verdict)

1. Section 0: say that `y_n` is normalized by `y_n = [y_1,y_(n-1)]`, and give one line for "`y_n` spans the center".
2. Section 1, direction `y_2`: mention the coefficient `x^2 r^(n-4) / (2(n-2)!)` of `y_n`. This is where `n > 4` is used, and a reader will ask.
3. Section 2, (4): "because `r <= T_m`" holds for large `m`, since `S_m/T_m -> 0`.
4. Section 2, [R3]: add that in the direction `a` the coordinate `n_n` is `o((S_m/T_m)^2)` too.
5. Numbering: "Lemma 1", "(3)" and "(5)" exist both here and in [R]. In Section 4 the inequality that is contradicted is [R](3), not (3) of this page; name it.
6. Section 4: "`y_n` into the center" can be replaced by the exact value `lambda^(n-2) mu^2 y_n`.
7. The claim says "a left translation followed by a graded automorphism", the proof gives the other order. The two sets of maps are the same.

## Note by the prover

After this review the text was changed only as the referees asked: the wording remarks were followed (definition of `y_n`, the central term in the limit for `y_2`, the reference in Section 4). The referee has not read these changes.

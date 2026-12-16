VERDICT: correct
REVIEWER: ga-qi-referee-1
PROVER: ga-recognize

I tried to break every line of sections 1 to 7 and did not succeed. I found no error and no gap that needs a new idea. Some steps are compressed; for each I give the missing sentence below. One sentence in claim.md (about the proof in arXiv 2611.12009) is not accurate and should be changed. It is not part of the proof.

The polynomial identities (group laws, invariance of the forms, structure equations, conjugations, the scaled identities of section 5) were done by hand and again with exact arithmetic in `ref1/check.py`; all came out true. The estimates and limit arguments were checked by hand only.

The sections below are about the first version of the text. The last section, "Final text", is about the final version.

## Section 1. Checked, correct

- Structure equations. `d gamma = -dU^dV`. `d delta = -dU^dW + U dU^dV = -alpha^gamma`. `d eps_G = -dU^dY + U dU^dW - (1/2)U^2 dU^dV = -alpha^delta`. `d(-V dW) = -dV^dW = -beta^gamma`, since `dV^dV = 0`. With `d omega(X,Y) = -omega([X,Y])` these are exactly the brackets of the claim.
- Left translations. Substitution gives back `gamma, delta, eps_G`; for example the `dV`-coefficient of the new `eps_G` has `u^3(1/6-1/2+1/2-1/6) = 0`, `u^2 U(-1/2+1-1/2) = 0`, `u U^2(1/2-1/2) = 0`, and `-U^3/6` remains. For `H` the form `-V dW` produces `-v dW - uv dV - uV dV`, which is minus the differential of `vW + uvV + (1/2)uV^2`. A diffeomorphism of a connected manifold that preserves a coframe is determined by the image of one point, so the maps form a group and give a group structure. Associativity was also checked directly.
- (1): from `g_1 h = g_2`, `W_2 = W_1 + W(h) + U_1 V(h)`. Correct.
- (2): along a unit speed path `|U| <= s`, so `|W| <= |g| + |g|^2/2`. The estimate for `b^t c^x` follows from `D <= D_c` and `|c^x|_c = |x|^(1/2)|c|_c`.
- Smoothing. The coordinates of `m^-1 h` are triangular, so `m` exists, is unique, smooth and equivariant. After moving `f(l_0)` to 1 only finitely many weight functions occur and the data stay in a compact set. So `f^*` of the five forms has bounded coefficients and the new map is at bounded distance from `f`. `G` has a lattice because its structure constants are rational.

## Section 2

**Lemma 1 (1). Checked, correct.** `F` is bilipschitz, so its Pansu derivative is an injective graded homomorphism, hence an automorphism. It sends `c` to a non-zero multiple of `c` (the second layer is `Rc`), and `[pa+qb, c] = pd`, so it preserves `Rb`. So the `b`-derivative of `U o F` is 0 almost everywhere, and Fubini along the flow of `b` is legitimate. Conjugations: `a^-s b^-t a^s = exp(-t(b - s c + (1/2)s^2 d - (1/6)s^3 e))`, which gives `exp(ts c - (1/2)ts^2 d + (1/6)ts^3 e)`; the formulas for `c` and `d` are also right, with the right signs. In the limit `s -> 0`, `ts = x`, the correction terms are `-(1/2)xs d + (1/6)xs^2 e -> 0`. The bound `C|s|` uses the invariance twice, as stated.

**Lemma 1 (2). Checked, correct.** A curve that is Lipschitz for `D_c` is absolutely continuous and horizontal almost everywhere. `U` is constant on it, so the velocity is a bounded measurable multiple of the field `b`, and by uniqueness for that equation the curve is `F(z) b^(v(t))`. `v` is bilipschitz from `R` to `R`, hence onto.

**Lemma 1 (3). Checked, correct.** `a^s b^t = exp(t e_s) a^s`. `K(y) b^v K(y)^-1 = exp(v e_(s(sigma)))` because the `A`-part of `K(y)` commutes with `b^v`. `U(K(y)) = s(sigma)` does not depend on `y`, so `k` is in `A`, and `|W(k)| <= |k|_c^2 <= 4C^2 sigma^2`. The `W`-coordinate of `exp(v e_s)` is exactly `v s`. Dropping `tb` is allowed: `W(F(g) b^v) = W(F(g)) + U(F(g)) v` and `U(F(g)) = 0` on `A`. The size is between `C^-1|sigma| C^-1|x/sigma|` and `C^2|x|`. The sign argument is right: `G` is connected, `v_z(1)` is continuous in `z` and never 0, and the limit is bounded away from 0.

**Lemma 2. Checked, correct, one step compressed.** The product of `H`, rescaled by `S_r`, differs from that of `G` by `(vW + uvV + (1/2)uV^2)/r`, which tends to 0. But convergence of the group laws alone does not give convergence of the distances. The missing argument, which I checked:
- Upper bound. Take a `D_c`-geodesic from 1 to `g`, scale it by `r`, and use the same controls `alpha, beta` in `H`. `U,V,W,Y` are the same and `Z` differs by `int V dW = O(r^3)`. This is a central factor of length `O(r^(3/4))` in `H`. So `D_H(1, S_r g) <= r|g|_c + O(r^(3/4))`.
- Lower bound. Take a shortest path in `H` from 1 to `S_r g` (length `O(r)`) and keep only its controls `alpha, beta`, in `G`. The end point changes by `O(r)` in `W`, `O(r^2)` in `Y`, `O(r^3)` in `Z`, so after `S_(1/r)` by `O(1/r)` in every coordinate.
Both are uniform for `g` in a compact set. It does not matter that `S_r` is not an automorphism of `H`. The rest is standard: the `F_k(g)` stay in a compact set, are bilipschitz up to `o(1)`, and the quasi-inverse gives a two-sided inverse of the limit. The constant is the multiplicative constant of `f`.

## Section 3. Checked, correct

- `P` is abelian, so the coordinate fields of `(t,x) -> z b^t c^x` are `b` and `c`; the pullbacks have bounded coefficients, uniformly in `z`. (3) is the pullback of the structure equations.
- Increments of `U_z` are values of `U_z'` with `z' = z b^t c^x`. This is where the supremum over all `z` in `E` is needed, and it is used correctly.
- (E1): the additive 1 from (2) is absorbed because `T >= 1`. With `S = C'T` it gives `s(T) <= C'T`.
- (E2): the number of steps is at most `S'/S + 1`, so the sum is at most `S' + S <= 2S'`.
- (E3): `F_k(b^(t_k/T_k) c^(x_k/T_k^2))` has `U`-coordinate `U_(z_k)(t_k,x_k)/T_k`, and the limit point lies in `A`. Contradiction to Lemma 1 (1), as stated.
- `s` is nondecreasing because `E(T,S)` is nondecreasing in `T`. (4) is right, including the case `S = s(T)` by monotonicity in `S`.
- (5): I checked the three ranges of `tau`. The suprema are finite since `m` is locally bounded. `tau_0 -> infinity` since `m(tau_0) - tau_0/4 >= N/4 - 1`. The range `theta T_k >= 1` corresponds to `tau >= 0`.
- (6): `E(T_k, S_k/2) > S_k/2` by (4), and the region is `|x| <= T_k S_k/2`. Correct. `kappa_k <= 1` because `M(T) >= T^(1/2)`.

## Section 4. Checked, correct

- (a) Bound: `E(RT_k, eRS_k) <= 2eRS_k`, on a region that contains `|x'| <= R^2`. Equicontinuity: with `S = e^2 theta^(1/4) S_k >= M(theta T_k) >= max(1, s(theta T_k))` the region is `|dx'| <= e^2 theta^(5/4)`, which contains the stated one. All bounds are uniform in the base point. For fixed `theta` the condition `theta >= 1/T_k` holds for large `k`, so Arzela-Ascoli applies.
- (b) `|x|^(1/2) = O((T_k S_k)^(1/2)) = o(T_k)` because `S_k = o(T_k)`. The limit of `V(t,0)/T_k` is `v_1(t')`.
- (c) In direction `t`: `C(1+S_k) T_k |dt'| / (T_k S_k)`. In direction `x`: the mixed term is `O(S_k (T_k S_k)^(1/2)) = o(T_k S_k)`, again because `S_k = o(T_k)`. For the two-sided bound the base point `z'` depends on `k, t', x_1'`. This is harmless: the limit `w` exists already, so for each triple `(t', x_1', x_2')` one may pass to a further subsequence, and the constant in Lemma 1 (3) depends only on `f`. So `w(t',.)` is injective, continuous and proper.
- `Psi` is a continuous bijection of the plane, hence a homeomorphism. (7) follows from uniform continuity of `g` on compact sets.
- Only `T_k`, `S_k`, `z_k` and `z'` depend on `k`; no constant does.

## Section 5. Checked, correct

- (8): for large `k`, `sup_K |Phi_k - Psi|` is smaller than the distance from `Psi(boundary of K)` to `supp phi`. So the degree of `Phi_k` at every point of `supp phi` is that of `Psi`, which is `+1` or `-1`. The formula is the area formula with degree for the smooth map `Phi_k`; `h` need only be continuous.
- Powers. `dt^dx = T_k^2 S_k dt'^dx'`. Hence `dV_k^dW_k = O(1)`; `dV_k^q_k`: `T^2 S/(T . T S^2) = 1/S`; `p_k^q_k`: `T^2 S/(T S . T S^2) = 1/S^2`; `dV_k^r_k`: `T^2 S/(T . T S^3) = 1/S^2`; `p_k^r_k`: `T^2 S/(T S . T S^3) = 1/S^3`. All as in (9). `dV^p/(T_k S_k^3) = (T_k/S_k^2) dV_k^dW_k`, so `kappa_k` is right.
- First law: `dY_k - q_k = u_k dW_k - (1/2)u_k^2 dV_k`; `int_K d phi_k^dY_k = 0` by Stokes. Sign and factor of (10) are right.
- Second law: `dA_2 = u_k du_k^(dW_k - u_k dV_k) = u_k du_k^p_k`, then `-u_k dq_k = -d(u_k q_k) + du_k^q_k`, and `du_k^q_k = -dr_k - kappa_k dV_k^dW_k`. Both uses of Stokes have the right sign. The common factor `n` cancels, so the orientation of `Psi` does not matter.
- Limits: `u_k` is replaced by `g o Phi_k` with error `o(1)` times a bounded area form, then (8) applies. Correct.

## Section 6. Checked, correct, two steps compressed

- Upper strip: `g_0(g_+ - g_0) - (1/2)(g_+^2 - g_0^2) = -(1/2)(g_+ - g_0)^2`. Lower strip: `g_0(g_0 - g_-) - (1/2)(g_0^2 - g_-^2) = +(1/2)(g_0 - g_-)^2`. Signs right.
- For a function that is only continuous: mollify. `(g_h)_V + ((1/2)g^2)_h,W = 0` holds pointwise with smooth functions; integrate over the strip between the `C^1` curves `xi` and `xi + eps` for `V_1 <= V <= V_2`, and let `h -> 0`, with uniform convergence on compact sets. This gives the integrated identity for `g`.
- Extension to a whole line: let `J` be the maximal interval on which the straight line through the point with slope `g_0` carries the constant value `g_0`. `J` is closed by continuity. At an end point Peano gives a curve on both sides; `g` is constant on it, so it is the same line. So `J = R`.

## Section 7. Checked, correct

If `g` is constant the left side of (11) is 0, so `kappa = 0`.
- Case `S_k = T_k^(1/2) > s(T_k)`: here `kappa_k = 1`, so this happens only finitely often.
- Case `S_k = s(T_k)`: (6) gives a limit point in `|t'| <= 1, |x'| <= 1/2` with `|u| >= 1/2`, against `u = u(0,0) = 0`.
Both cases are covered.

## Search for a global reason against the statement or the method

- Direct check of the critical size. If `|U| <= S` on `|t| <= T, |x| <= TS`, the area term `int dV^p` is of order `T . TS`, and it must be balanced by the boundary terms of `(1/2)U^2 dW - (1/3)U^3 dV`, which are `O(S^2 . TS)`. So `S >= c T^(1/2)`. This agrees with `kappa = T/S^2`.
- Self maps `G -> G`. The term `kappa` is absent, and the method gives no contradiction. Good.
- Self maps `H -> H`. On the surfaces `z b^t c^x` of `H` the coordinate field of `t` is `b + x e`, so `r` gets the unbounded part `x dt`, and its differential cancels the term `kappa`. The method does not exclude the identity of `H`. Good.
- Known weak equivalences. `G` and `H` are sublinearly bilipschitz equivalent with error `r^(3/4)` (from step 4 with exponent `1 - 1/4`), and lattices in them are `L^p` orbit equivalent for some `p > 1`. Neither gives bounded pullbacks of `eps_H`, which the proof needs at (9). No conflict.
- Shock waves would allow energy loss. They are excluded only by the continuity of `u`, that is by the factor `theta^(1/4)` in (5), which comes from `M(T) >= T^(1/2)`. This is the point I attacked most; it holds.

## claim.md

Checked against the texts on disk: Conjecture 19.114; "seem to be the smallest open case"; the isomorphic cohomology algebras; Dehn function `n^5` for both groups; Theorem 1.4 of arXiv 2505.17865 and the contradiction with Theorem 1.1 of arXiv 2611.12009. The corollary is right: in dimension at most 5 the survey leaves only `l_{5,3}, l_{5,5}` and `l_{5,6}, l_{5,7}` after Pansu's theorem, and I recomputed the rank of `S^2 H^2 -> H^4` for the first pair (1 and 2), so Sauer's theorem separates it.

Wording that should change:
1. "Its proof uses the statement that every distal system is equicontinuous (Remark 2.23), which is false." The paper states this remark, and it is false (`(x,y) -> (x+a, y+x)` on the torus, `a` irrational). But I found no later place that cites it: the proof passes to the maximal equicontinuous factor. A false step that is used: section 7 says that the action on the one-point compactification is minimal, while section 5 says that it fixes the added point. Proposed text: "The paper states that every distal system is equicontinuous (Remark 2.23), which is false, and its proof treats the action on a one-point compactification as minimal although the added point is fixed."
2. Title and first lines: "the smallest open pair" should be "the pair that Cornulier's survey names as what seems to be the smallest open case".
3. "Idea of the proof": the constant energy loss occurs only if `u` has size `T^(1/2)`. If `u` is larger, the limit loses nothing but is not constant. Say: "The limit is a continuous solution of Burgers' equation on the whole plane that either is not constant or loses the energy `u^2/2` at a constant positive rate. Both are impossible."
4. Kyed and Petersen: only the classification theorem was withdrawn in version 2; the rest of the paper was published. Say "the theorem was withdrawn". I saw this in search results, not in the paper itself.

Suggested additions to route.md (none changes the argument):
1. Lemma 2: add the two comparisons of paths given above, or cite the exact form of Pansu's theorem for these coordinates.
2. Section 4 (c): add "for fixed `t', x_1', x_2'` pass to a further subsequence; the limit does not depend on it".
3. Lemma 3: add the mollification and the maximal interval.
4. Lemma 1 (1): add "`F` is bilipschitz, so the derivative is injective; it maps `c` to a non-zero multiple of `c`".

Prior work: three searches (the pair, the title of the withdrawn paper, the paper of Xie). arXiv 1308.3027 is X. Xie, "Quasiconformal maps on model Filiform groups", as cited. I found no earlier proof for this pair. arXiv 2610.13055 (October 2026, multiplicative gaps for quasi-isometries of nilpotent groups) is related; a word search of its text shows no mention of filiform groups or of this pair.

## Final text

I compared the final route.md and claim.md with the first version line by line, and checked every change. **The verdict stands: correct.** No error remains in the proof. One wording in the title of claim.md must be changed (last part of this section). The new identities were also checked in exact arithmetic (`ref1/check2.py`): the end point in Lemma 1 (3), the pullbacks under `S_r`, and the central fourfold commutator, all true.

**Lemma 1 (1), injectivity. Correct.** `F` is bilipschitz, so its derivative does not shrink any `|g|_c` to 0 and is injective. Then it maps `c` to a non-zero multiple of `c`, and `[x,c] = 0` is preserved.

**Lemma 1 (3), new proof by a path. Correct.**
- `F(y)` has `U = 0` because `y` is in `A`, and `dW = U dV` uses the coordinate `U` itself, not a difference. So the bookkeeping is right.
- Pieces in the direction `a`: `|U| = |s(.)| <= C sigma` and the length of the image is at most `C sigma`, so the change of `W` is at most `C^2 sigma^2`. On the way back `U` also runs only between `s(sigma)` and 0.
- First piece in the direction `b`: `U = s(sigma)` is constant and `V` changes by `v_z(t)`, so `W` changes by exactly `s(sigma) v_z(t)`. Last piece: it lies in `A`, so `U = 0`.
- End point: `y a^sigma b^t a^-sigma b^-t = y exp(t sigma c + (1/2) t sigma^2 d + (1/6) t sigma^3 e)`. With `t = x/sigma` this is the formula in the text, and it tends to `y c^x`.
- Size and sign are as before. This proof is shorter than the old one and needs no product `K(y)`.

**Lemma 2, the new direct proof. Correct, for `G` and for `H`.**
- The metric. `(1/r) S_r^*` of the five forms is `alpha, beta, r gamma, r^2 delta, r^3 eps_G`. For `H` the last one is `(1/r)(r^4 eps_G - r^3 V dW) = r^3 (eps_G - (1/r) V dW)`. As in the text.
- `D_c <= D_r + o(1)`. Let `L` bound the length for `D_r`. The integrals of `|gamma|, |delta|, |eps|` are at most `L/r, L/r^2, L/r^3`. The path stays in a compact set that does not depend on `r >= 1`. In `H`, `eps_G = eps + (1/r) V dW`, and `dW = gamma + U beta` has a bounded integral, so `eps_G` contributes `O(1/r)`. The horizontal path has the same `U, V`. The differences are: in `dW`, `gamma`; in `dY`, `delta + U gamma`; in `dZ`, `eps_G + U(delta + U gamma) - (1/2)U^2 gamma`. So the end points differ by `O(1/r)` in every coordinate. On compact sets `D_c` is at most a constant times the fourth root of the coordinate distance (step 4), which gives `O(r^(-1/4))`. The length for `D_c` of the horizontal path is at most the length for `D_r` of the first path.
- `D_r <= D_c + o(1)`. With `gamma = delta = eps = 0` the coordinates `U, V, W, Y` are the same. `Z` is the same for `G` and changes by `(1/r) int V dW = O(1/r)` for `H`. After `S_r` this is `r^4 . O(1/r) = O(r^3)`. A change of `Z` is multiplication by a central element. `[a^s,[a^s,[a^s,b^s]]] = e^(s^4)` holds exactly in both groups, so `|e^z| <= C(1 + |z|^(1/4))`. This gives `O(r^(3/4))` in `D` and `O(r^(-1/4))` in `D_r`.
- All constants are uniform for `g, h` in a compact set.
- Arzela-Ascoli also needs that the points `F_k(g)` stay in a compact set. This follows from the same remark, that a path of bounded length for `D_r` stays in a compact set. The text uses it silently; half a sentence would help, but it is not a gap.

**Lemma 3, additions. Correct.** Mollifying `g` and `g^2` separately keeps the linear equation between them, and both converge uniformly on compact sets, so Green's formula passes to the limit. For the maximal segment: at an end point Peano gives a solution on both sides, `g` is constant on it with the same value, so it is a segment of the same line and extends the first one.

**Other changes in route.md. Correct.** The bound `T(eta) >= 1/eta` makes `E(T, eta T)` defined. In 4 (a) "`u_k` changes" instead of "`|u_k|` changes" is the right statement. In 4 (c) the further subsequence is now mentioned. The remark on `f_z` in section 3 is right. The new title is right.

**claim.md.** My earlier remarks are settled. I checked the new statements against the sources.
- Must be changed: the title says "quasi-isometric nilpotent Lie groups of dimension at most five are isomorphic". Without "simply connected" this is false: `R` and `R x S^1` are quasi-isometric nilpotent Lie groups. The corollary itself has the words. The title should say "quasi-isometric simply connected nilpotent Lie groups".
- Should be more exact: Kivioja, Le Donne and Nicolussi Golo (arXiv 2104.00368, Section 5) say this about simply connected Lie groups of polynomial growth in dimension 5, in their notation for the pair `A_{5,6}`, `A_{5,2}`. Say "the only pair of simply connected Lie groups of polynomial growth left open in dimension 5".
- Correct: the sentence on Lemma 5.1 of arXiv 2611.12009. An infinite group that acts properly discontinuously on the coupling space moves every point out of every compact set, so the distance to the added point has infimum 0. The lemma is used in section 5.2 there. This replaces my own proposal and is better.
- Correct: the sentence on Kyed and Petersen. The arXiv comment on version 2 says that the result was removed "due to a flaw in the proof".
- Correct: the new "Idea of the proof", the remark on Sauer's theorem and lattices, and the role of dimension and growth degree.

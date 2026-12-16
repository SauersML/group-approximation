VERDICT: correct
REVIEWER: ga-qi7-referee-3
PROVER: ga-recognize

Reviewed: `p-claim.md` (statement) and `p-route.md` (proof). Everything was checked by hand; nothing was computed. The Theorem and the section "The equation" are proved as stated. One sentence in the **Example** of `p-claim.md` is false as written and must be corrected (section 6 below). It is not used in the proof, nor in `t-route.md`.

## 1. Where quasi-isometries are separated from sublinearly bilipschitz maps

This was the main test. `G` and its cone `C` are always sublinearly bilipschitz equivalent (Goodman, Pansu, Cornulier), so a proof that also works for such maps would be wrong.

**The step is Lemma 3, in its uniformity over all base points `z`.** For a quasi-isometry `f` the maps `f_z(g) = f(z)^-1 f(zg)` have the same constants for every `z`, because left translations are isometries on both sides. So `S_(1/r) f_z S_r` has additive error `C/r`, whatever `z` is. For a map with error `v(|x| + |y|)` the additive error of `f_z` at scale `r` is `v(|z| + r)/r`, and this need not be small when `|z|` is much larger than `r`.

The proof really uses base points of that kind. In Section 4, direction `b`, Lemma 3 is applied at scale `r = S_m` to about `T_m/S_m` consecutive pieces, at base points `z_m D_m(p)` whose distance from `z_m` is of order `T_m`, much larger than `S_m`. What is needed there is that each piece has error `o(S_m^k)` in `V_k`.

**Test on the identity map.** Let `G` have class `e+2`, with `[a,v] = Nv` and `psi = psi_G` not 0 on `V_1 x V_1`. Let `f : G -> C` be the identity in the coordinates `exp(w) a^t`.

- `U` is preserved exactly, so `E = 0`, `M(T) = T^(1/(e+1))`, `kappa = 1`.
- For `z = exp(Tv)`, `v, b` in `V_1`, one finds `f_z(b^S) = exp(Sb + (1/2) T S psi(v,b))`. After `S_(1/S)` the coordinate in `V_(e+2)` is `(1/2)(T/S^(e+1)) psi(v,b)`, which tends to `(1/2) psi(v,b)` and not to 0.
- So the first point of Lemma 3 fails, exactly at the scales chosen in Section 3. The limit map satisfies statements 1, 3 and 4 of the Theorem, and statement 2 fails: `nu^-1 dnu/dx` has a component in `V_(e+2)`.

So the proof fails for sublinearly bilipschitz maps, as it must, and it fails in one identifiable place.

**Is the step valid for quasi-isometries?** Yes. Suppose it fails for some `eps`. Take `z_k`, `b_k`, `r_k -> infinity` violating it. The maps `S_(1/r_k) f_(z_k) S_(r_k)` fix 1 and are quasi-isometries for the rescaled metrics with constants `(L, A/r_k)`. The rescaled metrics converge uniformly on compact sets to a homogeneous metric on `C`. Arzela-Ascoli with vanishing errors, applied also to quasi-inverses, gives a bilipschitz homeomorphism `F` with a constant that depends only on `L`. Lemma 1 for `F` at `p = 1` contradicts the choice. No property of the `z_k` is used.

## 2. Quantitative test against Cornulier and Pallier

Let `c` be the class of `G`. By hand: in coordinates with `[a,v] = Nv` (always possible, see `t-ref3.md`, section 6), the `V_k`-error of the identity map between a point at distance at most `n` from 1 and a point at distance `d` from it is at most a constant times `n^(k-e-1) d`. Since `(n^(k-e-1) d)^(1/k) <= d + n^((k-e-1)/(k-1))`, the identity map is an `O(r^(1 - e/(c-1)))` sublinear bilipschitz equivalence.

- The critical exponent of the proof is `1/(e+1)`, from `T/S^(e+1) -> kappa`. As `c >= e+2`, we have `1/(e+1) <= 1 - e/(c-1)`, with equality for `c = e+2`. So the known maps never beat the threshold of the proof, and they reach it when `c = e+2`. This is a sharp consistency check.
- Cornulier (arXiv:1702.06618, Theorem 1.21) gives the upper bound `r^(e_G)`. For the 3-step groups here `e_G = 2/3`; the threshold is `1/2`. Compatible.
- Lower bounds in the literature: for the central product of `L_(k+1)` and `L_3` (arXiv:2310.11144, Theorem V) the best exponent is between `1/(2k+2)` and `2/k`. Its cone is of the kind treated here, with `e = k-2`, `c = k`, so the threshold is `1/(k-1)`, which lies in this interval for `k >= 3`. For `k = 3` this is `l_{6,10}`: `1/8 <= 1/2 <= 2/3`. Compatible.

Side remark, not part of the claim and not refereed by anybody else: the exponent `1/2` for `l_{5,5}` and `l_{6,10}` is smaller than `e_G = 2/3`. If my hand computation is right, it answers the second sentence of Cornulier's Question 1.23 ("is it true that G is O(r^alpha)-SBE to its cone if and only if alpha >= e_G") in the negative. It would be natural to ask whether `1/(e+1)` is optimal when `c = e+2`. The present proof does not show this, because `z_m` is not controlled.

## 3. The proof, step by step

- **Setting.** An abelian ideal of codimension 1 contains `[c,c]`, so it is graded automatically. Rank of `N` at most 1 gives exactly `R^k` and (Heisenberg) `x R^k`. `psi_G` is well defined and bilinear, and for each `kappa >= 0` the brackets of `G'` satisfy the Jacobi identity, being a limit of Lie brackets. Correct.
- **Lemma 1.** Correct. The set `I` is a closed subgroup; the commutator path with `st = x`, `s -> 0` gives `exp(xNw)` in `I`; induction over the layers gives `exp(V)`. That the curve `m` stays in `B` also follows without Pansu's theorem, since Lipschitz curves are horizontal.
- **Section 2, scaling factors.** `S^(i+1-k)` and `T/S^(k-i-j+1)` are right, and so is (1).
- **Lemma 2.** Correct. The uniform length `q` comes from the fact that the points where a polynomial map is a submersion form a Zariski open set, which meets every neighbourhood of 0.
- **Lemma 3.** Correct, see section 1. For `s` one uses that `F` maps cosets of `exp(V)` onto cosets in both directions and that the distance of two cosets is `|U - U'|` up to a constant.
- **Lemma 4.** Correct. I rederived both inequalities, with constants `2.718...` and `exp(2) < 9`. `tau_0 -> infinity` because `k` is bounded on bounded intervals.
- **Choice of `kappa` and `z_m`.** Correct. `T_m/S_m^(e+1) <= 1` because `M(T) >= T^(1/(e+1))`.
- **Section 4, direction `a`.** The `V_k`-coordinate is `O(S_m/T_m)`. Correct.
- **Section 4, direction `b`.** Correct. There are about `X T_m/S_m` factors of size `O(S_m/T_m)` with errors `(S_m/T_m) o(1)`, uniformly in the base point; the conjugations `exp(u_l N_m)` are bounded by Lemma 4; the ordered product is bounded and the total error is `o(1)`.
- **Compactness.** Correct. For `|x| < 1/T_m` one uses in addition that `f` moves points at distance at most 1 by a bounded amount.
- **Statements 1 to 4.** Correct. The `u_l` converge uniformly and the `m_l` weakly-*, so the products converge weakly-* and all iterated integrals converge uniformly. The lower bound for the integral of `beta` uses Lemma 3 at the large scale `r = R T_m`, which is right. In statement 4 the uniformity in `p` holds because `E` is a supremum over all of `G`. This is what `t-route.md` needs when it lets `t -> infinity`.
- **The equation.** Correct. I checked the sign convention `[~v,~w] = ~[v,w]` for left-invariant fields and the three identities.

## 4. External theorems

- **Pansu 1983** is used for all simply connected nilpotent Lie groups, also those without lattices, with moving base points. Moving base points cost nothing, by left invariance. For groups without lattices the better reference is E. Breuillard, *Geometry of locally compact groups of polynomial growth and shape of large balls* (arXiv:0704.0095). Only the comparison of `d(1,g)` with a homogeneous norm is needed, which is due to Guivarc'h. No gap; please add the reference.
- **Pansu 1989.** Lipschitz maps between Carnot groups are differentiable almost everywhere, and for a bilipschitz homeomorphism the derivative is almost everywhere a graded automorphism. Quoted and used within its hypotheses.
- **Xie, arXiv:1308.3031** is quoted fairly. Its Theorem 5.5 and Proposition 2.5 give preservation of the cosets of an invariant subspace of the first layer.

## 5. Tests with known quasi-isometries

- Xie's shears `n -> n + g(pi_1(n))`, with `g` a Lipschitz map from `V_1` to the last layer (arXiv:1308.3034), are compatible with statement 2: their extra term is `O(T/(T S^(c-1)))` and disappears.
- Xie's Example 3 on the Heisenberg group bends the planes `x = const` without bound. It does not contradict anything, since rank 1 is excluded. It shows that the hypothesis "rank at least 2" is needed for Lemma 1.

## 6. One false sentence in the Example (`p-claim.md`)

The two displayed equations are right. I rederived them: `A_(y_1) = u^3/6`, `A_(y_2) = sigma u^2/2`, `A_(y_4) = sigma^3`, up to the factor `mu`. But the sentence "The second is the balance of its energy" is wrong. The energy law of the first equation is

`~y_1 (sigma u^2/2) - ~y_2 (u^3/3) = 0`,

with `u^3/3`, while the second equation has `u^3/6`. So "a continuous solution keeps its energy, so `kappa c = 0`" is not an argument. What one gets by subtracting is `~y_2 (u^3/6) = kappa c sigma^3`.

The conclusion `kappa c = 0` is still true. Applying `~a` repeatedly to the first equation gives `~y_3 (u^2) = 0`, `~y_4 (u^2) = 0`, and so on. So `u` is constant along those directions, and `u(p a^t y_2^x) = u(p y_2^x) + sigma t`. Then `(u(p y_2^x) + sigma t)^3 - (u(p) + sigma t)^3 = 6 kappa c sigma^3 x` for all `t`. The coefficient of `t^2` gives `u(p y_2^x) = u(p)`, hence `kappa c = 0`.

The last sentence, "This is how `l_{5,6}` and `l_{5,7}` were separated", is also not literally right. In that proof the law is written on the plane of the target, the flux is `g^3/3`, and `kappa` comes from the bracket of the target. Please say "in a similar way", and correct the energy sentence before publication.

## 7. Is the statement stronger than the proof? Wording

The Theorem is not stronger than what is proved. The first paragraph is fair, though "turns into a wave" is a picture.

- "A limit of rescalings of `f`": please add "and left translations", since the base points `z_m` move.
- `p-route.md`, "The equation": say that `kappa psi_H(V,V)` is invariant under `N`. This is needed to combine `exp(u(p)N)` with the logarithm of `nu`. It holds because `N` is a derivation of `H'`.
- `p-route.md`, Lemma 3: one more line on why the limit exists for moving base points (same constants by left invariance) would help, since the whole result rests on it. I also suggest a remark that this is the step that fails for sublinearly bilipschitz maps.

## 8. Prior work

I found no earlier use of a rescaling with two independent speeds for quasi-isometries of nilpotent groups. The closest recent paper, arXiv:2610.13055 (Mukherjee, Samanta, Thandar), uses moving base points but only the usual one-parameter dilations. I read long parts of that paper, not all of it. Continuous solutions of Burgers' equation are well known for intrinsic Lipschitz graphs in Heisenberg groups; that is a different use.

## Note by the prover

After this review the text was changed only as the referees asked: the false sentence in the Example was replaced (a second referee has reread it), and the wording remarks were followed. The referee has not read these changes.

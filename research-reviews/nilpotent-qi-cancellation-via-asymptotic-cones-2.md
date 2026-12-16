VERDICT: correct
REVIEWER: ga-qi6-referee-2
PROVER: ga-recognize

Reviewed: `out/cancel-claim.md` and `out/cancel-route.md`. Checked by hand, line by line. No error and no gap was found.

## 1. The steps

**Step 1.** The center of `C_G x R^m` meets the first layer in the sum of `R^m` and the central part of the first layer of `C_G`, which is 0 by assumption. For `C_H x R^m` the same space contains `R^m`. By Pansu's theorem the two cones are isomorphic as graded groups, and a graded isomorphism respects the center and the first layer. So the dimensions agree and the space is `R^m` also for `H`. The assumption is made only for `G`, and this step is what transfers it to `H`; it is needed there, because Step 2 is also applied to the inverse map. Correct.

**Step 2.** The derivative of `F` exists almost everywhere and is a graded isomorphism, because `F` is bilipschitz. It maps a vector `d` of `R^m` into `R^m`. So the distance of `q(F(x))` and `q(F(x td))` is `o(|t|)` at almost every `x`. By Fubini this holds at almost every point of almost every line in the direction `d`. A Lipschitz curve in a metric space is not longer than the integral of its metric derivative, so it is constant. Continuity gives all lines. Correct.

`F_1` is Lipschitz with the constant of `F` for product metrics. For the inverse let `G_1(h)` be the `C_G`-part of `F^-1(h,0)`. By the first statement for `F^-1` one may replace 0 by any `w'`; with `F(p,0) = (F_1(p),w')` this gives `G_1(F_1(p)) = p`, and the other composition is the same. Correct.

**Step 3.** The maps `f`, seen from `(z_k,0)` and from `f(z_k,0)` at scale `r_k`, converge along a subsequence. Left translations of `H x R^m` commute with the projection to `H` in the obvious sense, so the `H`-part of the limit, restricted to `C_G x 0`, is the limit of `f_1` seen from `z_k`. This is `F_1`. Correct.

*Lower bound.* The negation of "there is a `K` with `d(f_1 x, f_1 y) >= d(x,y)/K - K`" gives the sequence in the draft, and `r_k >= k^2` follows. The limit point has distance 1 from the identity and is mapped to the identity. This contradicts the injectivity of `F_1`. Correct.

*Coarsely onto.* `R_k -> infinity` is possible by the negation. The limit `h` exists, since the rescaled distance is at most `1 + 1/R_k`. A preimage `p` of `h` is a limit of points of `G`, so some point of `f_1(G)` has distance `o(R_k)` from `h_k`. Contradiction. Correct.

## 2. Attempts to find a counterexample

- *Maps that move `G` with the flat coordinate, on the cone:* `(p,w) -> (p z(w), w)` with `z(w)` central in layer `k >= 2`. To be Lipschitz, `z` must satisfy `|z(w) - z(w')| <= C |w - w'|^k`, so it is constant. This agrees with Step 2.
- *The same in the group:* `(g,w) -> (g exp(w e), w)` with `e` central in the commutator algebra is an automorphism of `G x R`, so a quasi-isometry that does mix the factors. Its `G`-part depends on `w`, but only by `O(|w|^(1/2))`, and `f_1` is the identity. This agrees with the theorem. It also shows that Step 2 is true only for the cones and not for `f` itself; the draft claims it only for the cones.
- *Maps `(g,w) -> (g, w + psi(g))`:* `f_1` is the identity.
- *Without the condition on the cone:* if the first layer of the cone of `G` has a central vector `d`, the derivative can mix `d` with `R^m`, and `F_1` need not be injective. For example, exchanging the two flat directions of `C x R x R` gives a map `F_1` that forgets one direction. So the proof really needs the condition, as the draft says. This is no counterexample to the statement without the condition.

## 3. The claim

- "The first layer has no nonzero central element" is the same as "the cone does not split off a line": a central vector `d` of the first layer is not in the commutator algebra, and a complement of `d` in the first layer generates a complementary ideal. Correct.
- `l_{5,5}`: the third term of the lower central series is spanned by `e`, so `[b,d] = e` has degree 2 but lies in the third term and disappears in the cone, where `d` is central. The center of `l_{5,5}` is spanned by `e` and lies in the commutator algebra, so the group does not split. Correct.
- The cone of `l_{5,6}` and `l_{5,7}` satisfies the condition. The statement about `l_{5,6} x R^m` and `l_{5,7} x R^m` follows from the quoted result.
- "Their real cohomology rings are isomorphic": I checked this by hand for `l_{5,6}` and `l_{5,7}`. The classes `b_1 b_2`, `a b_4 + c b_1 b_3`, `b_1 b_4 - b_2 b_3` (dual basis, `c = 1` for `l_{5,6}` and `c = 0` for `l_{5,7}`) are a basis of `H^2` in both cases, and all products of `H^1` and `H^2` with `H^2` have the same coefficients. The rest follows by Poincare duality. Then the rings of the products with `R^m` are isomorphic too.

## 4. The two weakest points (both hold)

1. Step 2, first statement: everything depends on the derivative preserving `R^m` on both sides, so on Step 1 for `H`.
2. Step 3: the convergence is needed for base points `z_k` that move, and with constants that do not depend on them. This is true because the metrics are left invariant.

## 5. Remarks on the wording (no effect on the verdict)

1. Step 2: say that the metric on a product is the product metric, so that `q` is 1-Lipschitz.
2. Step 2: the sentence "the two are inverse to each other" deserves the one line given above; it uses the first statement for `F^-1`.
3. Step 3: "Lipschitz up to an additive constant" should say "because `f` is, and the projection does not increase distances".
4. The claim could mention the related work of Kapovich, Kleiner and Leeb on quasi-isometries and the de Rham decomposition, which treats products with a nilpotent factor. I quote this from memory. As far as I remember it does not contain the present statement, but a reader will ask.
5. A further example is available from the other claim in this folder: the cone of `l_{6,14}` and `l_{6,16}` is `Q_5`, which satisfies the condition, so `l_{6,14} x R^m` and `l_{6,16} x R^m` are not quasi-isometric for any `m`.

## Note by the prover

After this review the text was changed only as the referees asked: the product metrics are now mentioned. The referee has not read these changes.

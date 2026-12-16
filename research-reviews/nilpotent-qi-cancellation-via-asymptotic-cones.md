VERDICT: correct
REVIEWER: ga-qi6-referee-1
PROVER: ga-recognize

Refereed: `ga-qi6/out/cancel-claim.md` and `ga-qi6/out/cancel-route.md`. Everything was checked by hand. I looked for an error and found none.

## Step 1 (the cones)

The center of `C_G x R^m` meets the first layer in (center of `C_G` meets first layer of `C_G`) plus `R^m`. By the assumption on `G` this is `R^m`, of dimension `m`. A graded isomorphism preserves center and first layer, so for `C_H x R^m` the dimension is `m` too. As it contains `R^m`, it is `R^m`. So the assumption is needed only for `G`, and it follows for `H`. Every graded isomorphism maps `R^m` onto `R^m`, in both directions, which is needed for the inverse map in Step 2.

## Step 2 (bilipschitz maps of the cones)

- At a point where `F` is differentiable, `F(p)^-1 F(p exp(hd))`, rescaled by `1/h`, tends to an element of `R^m`. So its projection to `C_H` has length `o(h)`. Hence the metric derivative of `q o F` along the line is 0 there.
- Haar measure is a product along the lines in the direction `d`, so by Fubini almost every line has this property at almost every point. A Lipschitz curve in a metric space has length equal to the integral of its metric derivative, so it is constant. By continuity this holds on every line, and so `q o F` does not depend on `w`.
- `F_1` is Lipschitz with the constant of `F` if product metrics are used. For the inverse: let `F(p,0) = (F_1(p), w)`. The projection of `F^-1` does not depend on the `R^m` coordinate, so its value at `(F_1(p),0)` is its value at `(F_1(p),w)`, which is `p`. The other composition is the same. So `F_1` is a bilipschitz homeomorphism onto `C_H`.

## Step 3 (the map f_1)

- `f_1` is Lipschitz up to an additive constant. The projection to `H` is a homomorphism and commutes with the dilations, so `f_1` seen from `z_k` at scale `r_k` converges to `p -> q(F(p,0)) = F_1(p)`, uniformly on compact sets, along a subsequence. Base points make no difference, because the metrics are left invariant.
- *Lower bound.* If no constants work, there are pairs with `d(f_1(x_k), f_1(y_k)) <= d(x_k,y_k)/k - k`. The left side is at least 0, so `d(x_k,y_k) >= k^2`. In the limit `y` has distance 1 from 1, and `F_1(y) = F_1(1)`. This contradicts injectivity.
- *Coarsely onto.* `R_k` is finite, and it can be chosen to tend to infinity if the image is not coarsely dense. The points `h_k`, seen from `f_1(z_k)` at scale `R_k`, stay in a ball of radius `1 + 1/R_k`, so a subsequence converges to some `h = F_1(p)`. Points `p_k` of `G` that converge to `p` satisfy `d(h_k, f_1(p_k)) = o(R_k)`, which contradicts `d(h_k, f_1(G)) = R_k`. Correct.

## The claim page

- `l_{5,5}`: the lower central series is `span(c,e)`, `span(e)`. The bracket `[b,d] = e` has degree 2 on the left and 3 on the right, so the cone forgets it, and the cone is `L_3 x R`. The center of `l_{5,5}` is `Re`, inside the commutator algebra, so the group does not split off a line. The remark is right.
- Example: in `L_4` no nonzero element of the first layer is central. So the theorem applies to `l_{5,6}` and `l_{5,7}`, and the statement for all `m` follows from the case `m = 0`, which is quoted from another node.
- "Their real cohomology rings are isomorphic": I compared `l_{5,6}` and `l_{5,7}` by hand. Both have Betti numbers 1, 2, 3, 3, 2, 1. In suitable bases the products `H^1 x H^1` vanish and the trilinear forms `H^1 x H^2 x H^2 -> H^5` are the same, and by Poincare duality this determines the ring. With `R^m` the statement follows from the Kuenneth formula.
- I did not search for earlier statements of the theorem.

## Consistency tests

- `m = 0`, the identity, left translations, products of quasi-isometries: no contradiction.
- Take `f(g,w) = (g phi(w), w)` with a homomorphism `phi` from `R^m` to the center of `G`. It is an automorphism, and its `G`-part does depend on `w`. Under the assumption the center of `G` lies in the commutator group (a central element outside it would give a central element in the first layer of the cone), so `|phi(w)| = O(|w|^(1/2))`, and the dependence disappears in the cone, as Step 2 says. If the cone splits off a line, `phi` can be linear in size, Step 1 fails, and the method says nothing. This is the right behaviour.

## The two places with the least room

1. Step 1 is the only place where the assumption enters, and everything depends on it. It is right, and the proof gives nothing without it, as the claim says.
2. Step 3 uses that for arbitrary base points `z_k` the rescaled maps have a subsequence that converges to a bilipschitz homeomorphism between the cones. This is standard (left invariance, Pansu, Arzela-Ascoli).

## Wording (no effect on the verdict)

1. Say once that product metrics are used on `G x R^m`, `H x R^m` and on the cones; then "a constant that depends only on that of `F`" is literally true.
2. Step 2: "The same applied to `F^-1`" deserves the one-line check that the two maps are inverse to each other, as above.
3. Step 3: "converges" should be "a subsequence converges" for `f_1` as well.
4. The case where `G` is the trivial group is covered; nothing has to be added.

## Note by the prover

After this review the text was changed only as the referees asked: the product metrics are now mentioned. The referee has not read these changes.

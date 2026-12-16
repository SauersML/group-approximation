VERDICT: correct
REVIEWER: referee-price
PROVER: ref-2v-hyperlinear

Read: `exact-copying-prices-of-v-and-2v.md`, SHA-256 `82bc190c48c34d423007ee0dcf24e6abe0a07a6f4e4d7638a00edd0076b6212b`; `exact-copying-prices-of-v-and-2v-proof.md`, SHA-256 `164718ca3f1dc8c1241f7c21f21babe0e1e6e6b2dbc13762448bd11cda1ce404`. Also the claims and routes named in `requires`.

## The statement in my words

If `A` consists of local similarities of a Cantor space supported in a clopen set `R`, has nontrivial elements supported in every open part of `R`, and has an element with an attracting fixed point, then `N` copies of `A` inside `A`, made by any homeomorphisms and with any commuting leftover, cost at least `N` letters, for every generating set. For the elements of V supported in `R != X` there is a matching linear upper bound. For the elements of 2V supported in a brick `R != X` the price is of order `log N`.

## Account

1. **Step 0.** Let `h` commute with `A_i` and move `y` in `R_i`. Choose an open `O` in `R_i` around `y` with `h(O)` disjoint from `O`, and `a != 1` in `A_i` supported in `O` (conjugate an element of `A` supported in `g_i^{-1}O`). Then `h a h^{-1}` is supported in `h(O)`, so it differs from `a`. So everything that commutes with `A_i` fixes `R_i` pointwise: the other `A_j`, and `T(A)`. If `R_i` met `R_j`, some nontrivial element of `A_j` would be supported in the intersection, where `A_j` is trivial. Since `g_i a g_i^{-1}` preserves `R_i`, `D(a)` acts on `R_i` as `g_i a g_i^{-1}`. The leftover `T` is covered.
2. **Cones.** I checked steps 1 and 2 of the cited route. A cone of `g` whose image lies in a cone of `f` is kept; otherwise its image is a disjoint union of cones of `f`, and these are different for different cones of `g`; so `c(fg) <= c(f) + c(g)`. On a cone, `g` multiplies distances by one factor `L`. If `L < 1` there is at most one fixed point; if `L >= 1` a fixed point does not attract, after the attracting neighbourhood has been shrunk into the cone. Also `c(g^{-1}) = c(g)`.
3. **Transfer of the attracting point.** The point `x` lies in `R`, since `a` is the identity on the open set `X - R` and there are no isolated points. After shrinking, the neighbourhood lies in `R`, and `g_i` carries it into `R_i`. So `g_i x` attracts for `D(a)`, for any homeomorphism `g_i`. The `N` points are different by step 1. `D(a)` is in `A`, so `c(D(a))` is defined, and `D(a)` is not trivial, so its word is not empty.
4. **The constant.** `N <= |a|_S p(N) max c(s) = C p(N)`, with `C` independent of `N`. Then `p(N)^k >= p(N^k) >= N^k/C`, so `p(N) >= N C^{-1/k}` for all `k`, and `p(N) >= N`. Submultiplicativity is applied to the pair `A < G` with `G` the group of all homeomorphisms, for which it is proved. Passing to a smaller `G` can only raise the price. `A` is not abelian, as the definition of the price requires: if `a` in `A` moves a small open set `O` off itself and `b != 1` in `A` is supported in `O`, then `a b a^{-1}` is supported in `a(O)`, so it is not `b`. The text now says this.
5. **Finite generation.** For the binary alphabet every nonempty clopen set is a union of `r >= 1` cones, and `X` can be cut into any number of cones, so `V_R` is conjugate to V by a piecewise prefix replacement.
6. **Upper bound for V.** Let the cone of `p` be properly inside a cone `K` contained in `R`. The complements in `K` of the cones of `p` and of `p0` are nonempty clopen sets, so `c` exists, with `c(pz) = p0z`. The cones `p1`, `p01`, `p001`, ... are disjoint. `gR = R_0` is possible in V because both sets are nonempty and proper. Then item 7 of `copying-prices-multiply` applies: the groups of elements supported in `c^i R_0` commute.
7. **Lower bound for 2V.** Intersections of image bricks of `g` with bricks of `f` are at most `b(f)b(g)` bricks, and their preimages are bricks. In a row `(px,qy) -> (ax,by)` with a fixed point, `a` and `p` are comparable, and so are `b` and `q`. If `|a| <= |p|`, the distances of first coordinates are multiplied by `2^{|p|-|a|} >= 1` as long as the orbit stays in the brick, and it does after shrinking the neighbourhood. So the fixed point does not attract. The same for the second coordinate. Otherwise both coordinates contract and the fixed point is unique. `B >= 2`, since a one-row table is the identity. So `N <= B^{|a|_S p(N)}`.
8. **Upper bound for 2V.** The cited Section 5 gives the word `F^{-k} T^k H^{-k} s Y^k`; I recomputed it, including `H^{-k}: (ax, bjy) -> (aix, by)`. So `p(2^k) <= C k` for one generating set, and for all by item 1 of `copying-prices-multiply`. Two bricks different from `X` are exchanged by an element of 2V, since complements can be cut into equally many bricks, and the price is invariant under conjugation. Monotonicity gives all `N >= 2`.

## How I tried to break it

- *Degenerate rooms.* For `R = X` step 0 would make `g_1 X = X` and `g_2 X = X` disjoint, so there is no copying map with `N >= 2`. The statement is empty then, and the claim now says so.
- *A clever leftover `T`.* `T` could cancel attracting points; it cannot, because it is the identity on every `R_i` (step 1).
- *Maps of a square that attract in one direction only.* Rows with `|a| > |p|`, `|b| <= |q|` have fixed points that do not attract; so there is no undercount.
- *Programs.* `D(s) = (s_0 c)^N c^{-N}` in V for `N <= 6` on random points; the word for 2V on 60 random tables, most of which do not preserve area.

## Weakest point

The word "attracting" in Step 3: the argument needs the shrunken neighbourhood. The text says so.

## Corrections

None needed. Optional wording: in Step 4 the cited section uses a generating set of torsion elements; for the others refer to item 1 of `copying-prices-multiply`.

## Not checked

That V and 2V are finitely generated and simple (cited from the literature). That particular Röver-Nekrashevych groups are finitely generated (assumed in the statement). Novelty.

## History

- Round 1: correct, files `ef4eee23...` and `e0aaf891...`, with wording corrections. Round 2: the case `R = X` is now called empty, with the right reason; the sentence that `A` is not abelian is added and is correct; the brick in Step 3 is now properly inside `R`. Verdict: correct.

**Note by the author, 2026-12-16.** After this review a link to `every-rational-copying-exponent-in-0-1-occurs` was added. The claim file therefore has a new hash. Statement and proof are unchanged.

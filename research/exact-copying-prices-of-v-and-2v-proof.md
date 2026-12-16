---
rg: 2
id: exact-copying-prices-of-v-and-2v-proof
kind: route
title: "Count attracting fixed points, and let multiplicativity of prices remove the constant"
target: exact-copying-prices-of-v-and-2v
requires: [copying-prices-multiply, local-similarity-groups-pay-linear-copying-cost, cheap-symmetric-copies-kill-matrix-models, brin-groups-nv-are-fp-and-simple]
---

**Step 0. Copies have disjoint places.** Let `X` be a compact metrizable space without isolated points, `R` open in `X`, and `A` a group of homeomorphisms that fix all points outside `R`, such that every nonempty open subset of `R` contains the support of a nontrivial element of `A`. Let `g_1, ..., g_N, T, D` be a copying map with places in the group of all homeomorphisms of `X`. Put `R_i = g_i R`. *Then the `R_i` are pairwise disjoint, and `T(A)` and all `A_j`, `j != i`, fix `R_i` pointwise.*

*Proof.* Let `h` be a homeomorphism that commutes with `A_i`, and suppose that `h(y) != y` for some `y` in `R_i`. There is an open neighbourhood `O` of `y` in `R_i` with `h(O)` disjoint from `O`. Some nontrivial `a` in `A_i` is supported in `O`. Then `h a h^{-1}` is supported in `h(O)`, so it is not `a`. This is a contradiction. So `A_j` and `T(A)` fix `R_i` pointwise. If `R_i` and `R_j` met, `A_j` would have a nontrivial element supported in the open set `R_i` intersected with `R_j`, on which it is trivial. QED

**Step 1. Lower bound for local similarities.** For a local similarity `g` let `c(g)` be the least number of cones. By steps 1 and 2 of the route of `local-similarity-groups-pay-linear-copying-cost`, `c(fg) <= c(f) + c(g)`, and `g` has at most `c(g)` attracting fixed points. Let `a` in `A` have an attracting fixed point `x`. It lies in `R`. By step 0, `D(a)` acts on the open set `R_i` as `g_i a g_i^{-1}`. So the `N` different points `g_i x` are attracting fixed points of `D(a)`, and

    N <= c(D(a)) <= |D(a)|_S max_s c(s) <= |a|_S p(N) max_s c(s)

for a copying map of least cost. (The identity is not counted among the generators; then `c(D(a))` is at most the sum of the numbers `c(s)` over the letters.) So `p(N) >= N/C` for all `N`, with `C` independent of `N`. By 3 of `copying-prices-multiply`, `p(N)^k >= p(N^k) >= N^k/C`, so `p(N) >= N C^{-1/k}` for all `k`. Hence `p(N) >= N`.

**The examples.** Every cone contains the support of an element of `V` with an attracting fixed point (step 4 of the route just cited). `V` is finitely generated (`brin-groups-nv-are-fp-and-simple` with `n = 1`), and `V_R` is isomorphic to V, since every nonempty clopen set is homeomorphic to `X` by a map that is a prefix replacement on finitely many cones. The groups `V_d(H)` contain `V_d`. The group `A` is not abelian: it has nontrivial elements with arbitrarily small supports, and conjugating by an element that moves such a support off itself changes them.

**Step 2. Upper bound for V.** Let `R != X`. There are an element `c` of `V_R` and a nonempty clopen subset `R_0` of `R` such that the sets `c^i R_0`, `i >= 0`, are pairwise disjoint: take `c` that sends the cone of `p` onto the cone of `p0` and is the identity outside some cone that contains the cone of `p` properly, and let `R_0` be the cone of `p1`. There is `g` in `V` with `gR = R_0`, since the complements of both sets are nonempty. By 7 of `copying-prices-multiply`, `p(N) <= c' N`.

**Step 3. Lower bound for 2V.** A *brick* is the set of pairs `(px, qy)`. For `g` in 2V let `b(g)` be the least number of bricks in a table of `g`. Then `b(fg) <= b(f) b(g)`: intersect the images of the bricks of `g` with the bricks of `f`. The intersection of two bricks is a brick or empty, and its preimage under `g` is a brick. A row `(px,qy) -> (a x, b y)` contains at most one attracting fixed point: if the brick contains a fixed point, `a` and `p` are comparable, and so are `b` and `q`. If `|a| <= |p|`, move the first coordinate of the fixed point a little; the distance of the first coordinates does not decrease as long as the orbit stays in the brick, so the fixed point is not attracting.
(As in the cited route, first shrink the attracting neighbourhood so that it lies in the brick.) The same holds for `b` and `q`. If `|a| > |p|` and `|b| > |q|`, the row is a contraction and has at most one fixed point.

The hypotheses of step 0 hold: every brick contains the support of a nontrivial element. The group `A` contains an element `a` with an attracting fixed point: map a brick `(p,q)` properly inside `R` onto `(p0, q0)` and extend it to `R`. So `N <= b(D(a)) <= B^{|a|_S p(N)}` with `B = max_s b(s) >= 2`, and `p(N) >= log N / (|a|_S log B)`.

**Step 4. Upper bound for 2V.** Section 5 of the route of `cheap-symmetric-copies-kill-matrix-models` gives `p(2^k) <= C k` for the brick `R = (0, empty)`. All groups `A` for bricks `R != X` are conjugate in 2V. With monotonicity, `p(N) <= C(1 + log_2 N)`. QED

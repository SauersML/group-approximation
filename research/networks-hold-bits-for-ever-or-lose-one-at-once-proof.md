---
rg: 2
id: networks-hold-bits-for-ever-or-lose-one-at-once-proof
kind: route
title: A forgotten region grows piece by piece; in a large piece that cannot be split, long averages shrink every small set of wrong cells
target: networks-hold-bits-for-ever-or-lose-one-at-once
requires: []
---

**Part 1.** Let `W` be the cut set, `|W| <= εn/(2B_r)`, and `N` the set of vertices at distance at most `r` from `W`. So `|N| <= εn/2`. The components of `G - W` have at most `εn/2` vertices. Put them together into blocks: merge two blocks as long as both have at most `εn/4` vertices. At the end there are blocks `P_1, ..., P_m` with at most `εn/2`
vertices, at most one of them with `εn/4` or fewer. So `m < 4/ε + 1 <= 5/ε`.

At step `j` the adversary sets all cells in `N ∪ P_j` to a fixed state. Let `A_j = N ∪ P_1 ∪ ... ∪ P_j`. *After step `j` the joint state of `A_j` does not depend on the start.* This is clear for the cells of `N ∪ P_j`. Let `v` be in `P_i` but not in `N`, with `i < j`. No vertex of `W` is within distance `r` of `v`. So the `r`-ball around `v` lies in the
component of `v` in `G - W`, hence in `P_i`, a part of `A_(j-1)`. The new state of `v` is computed from the states there one step earlier, which do not depend on the start. After step `m` this holds for `A_m`, which is everything.

**Constants for parts 2 and 3.** Let `0 < ρ <= 1/2`, `θ = ρ²/2`, `a = θη/8`, `β = θ²η/16`, and let `K > 512 D²/(θ⁵δ²η)` be an integer.

**A large piece that cannot be split.** Let `G` not be `(η, δ)`-cuttable. *There is `U ⊂ V` with `|U| > ηn` such that every `S ⊂ U` with `|S| >= βn` and `|U - S| >= βn` has at least `δβn` edges to `U - S`.* Start with the one part `V`. As long as some part with more than `ηn` vertices has a subset `S` that violates this, split the part into `S` and the rest.
All parts that arise have at least `βn` vertices, so there are at most `1/β` splittings, and they cut fewer than `δn` edges. If all parts had at most `ηn` vertices at the end, then removing one end of every cut edge would show that `G` is `(η, δ)`-cuttable. So a part with more than `ηn` vertices is left, and it has no such `S`.

**The averaging operator.** Let `L` be the Laplacian of the graph induced on `U`, and `M = 1 - L/(2D)`. Since `0 <= L <= 2D`, we have `0 <= M <= 1`. `M` is symmetric, has nonnegative entries, and its rows sum to `1`. `M^K f(v)` depends only on the values of `f` in the `K`-ball around `v`.

**Lemma.** *If `S ⊂ U` and `|S| <= an`, then `M^K 1_S >= ρ` holds at no more than `an/2` vertices.*

Suppose it holds at more. Then `||M^K 1_S||² > ρ²an/2 = θan`. The numbers `||M^k 1_S||²` decrease from `|S| <= an`, so for some `k < K` two consecutive ones differ by at most `an/K`. Let `h = M^k 1_S`. Then `0 <= h <= 1`, `Σh <= an`, `||h||² > θan`. From `1 - M² >= 1 - M` we get

`(1/2D) Σ_(xy) (h(x) - h(y))² = <(1-M)h, h> <= ||h||² - ||Mh||² <= an/K`,

with the sum over the edges in `U`, at most `Dn/2` of them. By Cauchy and Schwarz `Σ_(xy) |h(x) - h(y)| <= Dn sqrt(a/K)`. The left side is the integral over `s` of the number of edges that leave the level set `{h > s}`. So for some `s` in `[θ/4, θ/2]` the set `S' = {h > s}` has at most `(4/θ) Dn sqrt(a/K)` edges to `U - S'`, and this is less than
`δβn` by the choice of `K`. On the other hand

- `|S'| <= Σh / s <= 4an/θ = ηn/2`, so `|U - S'| > ηn/2 >= βn`;
- `|S'|` is at least the sum of `h²` over `{h > θ/2}`, which is at least `||h||² - (θ/2) Σh >= θan/2 = βn`.

This contradicts the choice of `U`.

**Part 2.** Take `ρ = 1/2`, so `θ = 1/8` and `a = η/64`. Cells outside `U` do nothing. A cell `v` in `U` with states `0, 1` takes the new state `1` if `M^K x(v) > 1/2`, and `0` otherwise. Start with all cells of `U` in the same state. Let `S` be the set of cells of `U` in the other state. If `|S| <= an`, then the cells that are wrong after the rule are among those with
`M^K 1_S >= 1/2`, at most `an/2`, and the adversary adds at most `εn = an/2`. So `|S| <= an` for ever. Since `|U| > ηn > 2an`, the majority in `U` tells the bit.

**Part 3.** Take `ρ = 1/20`, so `θ = 1/800`, `a = η/6400`, `ε = a/2`. Give each vertex `v` of `U` exactly `2D` steps: one to each neighbour in `U`, the others stay at `v`. The reverse of a step is a step, and a step that stays is its own reverse. Let `q = (2D)^K`. There are `q` walks of `K` steps from each vertex, `M^K(v, w)` is the share of them that end in
`w`, and `ω → ω'` (all steps reversed, in the opposite order) is an involution on the set `Ω` of the `|U|q` walks.

Let `C_0` be a linear binary code of length `q`, dimension at least `0.52q` and distance more than `q/10`. It exists by Gilbert and Varshamov, since `1 - H(0.1) > 0.53` and `q` is large. Let `C` be the space of all `c: Ω → F_2` with `c(ω') = c(ω)`, such that for every `v` the restriction `c_v` to the walks from `v` is in `C_0`. Invariance leaves dimension at
least `|U|q/2`, and each vertex adds at most `0.48q` conditions, so `dim C >= 0.02|U|q`.

The state of `v` is an element `y_v` of `C_0`; every other state is read as `0`. *Rule:* for each walk `ω` from `v`, with end `w`, read the bit `y_w(ω')`. If some element of `C_0` differs from the word obtained in fewer than `q/20` places, it is unique, and it is the new state of `v`. Otherwise the new state is `0`.

Start with `y_v = c_v` for a `c` in `C`, and let `S` be the set of `v` with `y_v ≠ c_v`. A walk from `v` that ends outside `S` delivers `c(ω') = c(ω)`. So `v` is right after the rule unless at least `1/20` of its walks end in `S`, that is `M^K 1_S(v) >= 1/20`. By the lemma `|S| <= an` for ever, as in part 2.

Two starts `c, d` in `C` therefore stay distinguishable for ever if they differ at more than `2an` vertices. At most `2^|U| · 2^(2anq)` elements of `C` differ from a given one at `2an` vertices or fewer, and `2anq = ηnq/3200 < |U|q/3200`. So at least `2^(0.02|U|q - |U| - |U|q/3200) >= 2^(0.01|U|q)` elements of `C` differ pairwise at more than `2an`
vertices. This is more than `2^(ηn)`.

**Part 4.** Let `W` be a cut set with `|W| <= δn` and components `C` of `G - W` with at most `ηn` vertices. The bags `W ∪ C`, arranged on a path, form a tree decomposition of width less than `(η + δ)n`.

Now let a tree decomposition of width `w` be given, with a root. As long as more than `ηn` vertices are left, take a lowest node such that the bags at and below it hold more than `ηn` of the vertices that are left. Put the vertices of its bag into `W`, and take away all vertices in the bags at and below it. The pieces cut off in this way lie below the children of the node, so
they have at most `ηn` vertices, and no edge joins two of them or leads from them to the rest. Every round takes away more than `ηn` vertices, so there are fewer than `1/η` rounds, and `|W| < (w + 1)/η`. If `G` is not `(η, δ)`-cuttable, then `(w + 1)/η > δn`.

**The equivalence for families.** Let `B_r` be a bound for all graphs of degree at most `D`. If for every `η, δ > 0` some member is `(η, δ)`-cuttable, then part 1 gives for every `ε, r` a member that loses every bit within `5/ε` steps. Otherwise parts 2 and 3 apply to all members with the same constants. This is the equivalence of the first three conditions.

If no member is `(η, δ)`-cuttable, then `tw(G) + 1 > ηδn` for all members by part 4. Conversely let `tw(G) + 1 >= cn` for all members, with `0 < c <= 1`. Then no member is `(c/4, c/4)`-cuttable. For `n < 2/c` nothing can be removed, since `cn/4 < 1`, and no component has at most `cn/4 < 1` vertices. For `n >= 2/c` we have `tw(G) >= cn - 1 >= cn/2`, and part 4 applies.

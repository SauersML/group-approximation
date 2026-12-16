---
rg: 2
id: op-hadwiger-zero-one-all-dims
kind: claim
title: For sign-symmetric bodies with extreme points in {-1,0,1}^d the fractional covering bound 2^d comes from random orders, and it becomes integral if one facet is larger than the others by log d or if the zero sets are spread out
---
**Setting.** `K ⊂ R^d` is a convex body (compact, convex, nonempty interior), invariant under all changes of signs of the coordinates, with all extreme points in `{-1,0,1}^d`. `V = {1,...,d}`, `Δ = {F ⊆ V : Σ_{i in F} e_i in K}`, a simplicial complex; its maximal elements are called facets, and they are the supports of the extreme points. "Good" is defined in [[op-zero-one-bodies-scheme-lemma]]. `I(K)` is the illumination number.

**Statement.**

1. *Fractional form.* There is a probability measure on the pairs (linear order `π` of `V`, `s in {0,1}^V`) such that for each facet `F` and each `σ in {0,1}^F`, the event "`s = σ` on `F`, and `F` is good for `π`" has probability at least `2^{-d}`.
2. *Fractional form at a vertex.* Let `V not in Δ`, let `N` be a facet with the largest number of elements, and let `a in V\N`. There is a probability measure on the pairs (linear order `π` of `V\{a}`, `s in {0,1}^{V\{a}}`) such that for each `G` with `a not in G`, `G ∪ {a} in Δ`, and each `σ in {0,1}^G`, the following event has probability at least `2^{-(d-2)}`: `s = σ` on `G`, and `{i in G : i below j} ∪ {j} in Δ` for all `j in V\{a}`, `j not in G`.
3. *All bodies of this kind.* `I(K) <= ⌈d ln 3⌉ · 2^d`.
4. *One large facet.* If some facet `N` (it is then a largest one, apart from a trivial case with `d = 2`) satisfies `Σ_F 2^{|F|} exp(-2^{|N|-|F|}) < 1`, the sum over all facets `F != N`, then `I(K) <= 2^d`. In particular this holds if `|F| <= |N| - log_2(d ln 3)` for all facets `F != N`.
5. *Spread zero sets.* Suppose that every extreme point of `K` has at least `p` zero coordinates, and that there are `p+1` extreme points with pairwise disjoint zero sets `Z_0,...,Z_p` such that the zero set of each extreme point is disjoint from at least one `Z_i`. Then `I(K) <= 2^d`. In particular this holds if every extreme point has exactly `p` zero coordinates and some `p+1` of the zero sets are pairwise disjoint.

**What it says.** The fractional form has the bound `2^d` without loss in every dimension. The rounding used here loses a factor of order `d` in general (this is no lower bound). There is no loss at all if one facet has about `log_2 d` more elements than the others (4). The argument fails if many facets are about as large as the largest. For those the opposite effect can help: if the zero sets are spread out, many orders are good for each facet, and `p+1` orders are enough (5).

**What was known (checked 2026-12-16).** For all centrally symmetric convex bodies the fractional illumination number is at most `2^d` (Naszódi); for all convex bodies see [[op-hadwiger-fractional-bound]]. Part 3 is an immediate consequence, so it is not a new bound: `K` has fewer than `3^d` extreme points, and `⌈2^d · d ln 3⌉` independent random directions illuminate all of them with positive probability. (The general bound for centrally symmetric bodies is `2^d · d(ln d + ln ln d + 5)`; see Corollary 2.12 in https://arxiv.org/abs/1602.06040.) What parts 1 and 2 add is the special form, with linear orders, which part 4 and the results in low dimensions use. Part 4 extends case 4 of [[op-hadwiger-zero-one-largest-facet]] in another range. For parts 4 and 5 no earlier result was found.

**Not covered.** `I(K) <= 2^d` for all bodies of this kind; that is open for `d >= 8` ([[op-hadwiger-zero-one-dim-seven]]).

## Attempts

On `I(K) <= 2^d` for all bodies of this kind, by one idea for all `d`. Notation: `N` a largest facet, `R = V\N`, `Y = F\N`.

1. **Rounding the fractional form.** *Where it breaks:* step (3) of the proof. For a facet with `|F| = |N|` the probability of failure is only bounded by about `1/e`, while there are up to `3^d` pairs `(F,σ)`. The local lemma does not help, because each pair shares sign vectors with exponentially many others. *What would revive it:* random bijections with enough structure for the facets of nearly the largest size, for instance linear ones, and independence only for the smaller facets.
2. **A fixed set of orders, chosen by the number of ones of `s`** (as in part 5). *Where it breaks:* a facet with `p` missing elements sees only `p+1` consecutive values, so `p+1` orders must serve everything. Let `d = 2p`, let `V` be a union of `p` pairs, and let the facets be the sets with one element from each pair (`K` is a parallelotope, a product of squares). An order is good for `F` iff in each pair the element of `F` is the higher one. So each order is good for exactly one of the `2^p` facets. *What would revive it:* combining it with linear colourings, which settle this example.
3. **Induction on `d` through the link of `R`.** The facets with `Y = R` are served inside `N` by a scheme of the link of `R`, whatever the position of `R` is (provided every element of `N` is in that link), and those with `|Y| = 1` by a parity; see [[op-hadwiger-zero-one-codim-two-short-proof]]. For `|R| = 2` nothing else occurs. *Where it breaks:* the facets with `2 <= |Y| < |R|`, first for `|R| = 3`, `|Y| = 2`. For `|N| = 4` they are handled in [[op-hadwiger-zero-one-dim-seven]], because the pairs `N\F` either allow a linear colouring or are all present. For `|N| >= 5` there are graphs of pairs in between. *What would revive it:* a rule that finds, for each such graph, an order of `N` depending on `z` that serves the pairs within each parity class of `z`.

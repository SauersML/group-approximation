---
rg: 2
id: linear-groups-get-as-rich-as-their-balls-grow
kind: claim
title: "Coins in linear groups: in SL_n(Z), and in every infinite finitely generated linear group over a number field without a nontrivial amenable normal subgroup, everybody gets rich at the same exponential rate as the balls grow, for every finite generating set"
distinct_from:
  how-fast-a-group-can-make-everybody-rich: that page defines the rate of enrichment and computes it for hyperbolic groups, free products and groups with rapid decay; here are linear groups, where rapid decay often fails.
  groups-that-flip-half-trees-stay-below-their-growth: there are groups without amenable normal subgroups in which the rate is smaller than the growth rate; here it is shown that linear groups over number fields are not of this kind.
---

**The question.** Every place of an infinite group `Γ` holds one coin, and everybody may pass the coin on over a distance of at most `r`. The page `how-fast-a-group-can-make-everybody-rich` shows that everybody can have `m(r)` coins in the end (rounded down), where `m(r)` is the infimum of `|F·B(r)|/|F|` over all finite non-empty sets `F`, and that `m(r)` grows like `γ^r`. Let `β(r) = |B(r)|`. The rate `γ` is at most the growth rate `v = lim β(r)^{1/r}` of the balls. An amenable normal subgroup can make `γ` smaller than `v`. Is this the only reason, if the elements of the group are matrices?

**Theorem.**

1. Let `Γ` be a finitely generated, discrete, Zariski dense subgroup of `SL_n(R)`, `n ≥ 2`, for example `SL_n(Z)`. For every finite generating set there is a `c > 0` with

   `m(r) ≥ c·β(r)/(r+1)^{n-1}` for all `r ≥ 0`.

   So `γ = v`. It follows that the balls grow very regularly: `v^r ≤ β(r) ≤ c^{-1}(r+1)^{n-1}·v^r`.

2. Let `Γ` be an infinite, finitely generated subgroup of `GL_n(K)`, where `K` is a number field, and let `N` be the largest amenable normal subgroup of `Γ`. For every finite generating set the rate `γ` of `Γ` is the growth rate of the quotient `Γ/N` with the images of the generators. In particular `γ = v` if `N` is trivial.

So for linear groups over number fields the rate is known: divide by the largest amenable normal subgroup, and count the balls.

**Compare.** For groups in general this is false. In the group of the planar tree on the page `how-fast-a-group-can-make-everybody-rich` the only amenable normal subgroup is the trivial one, but `γ < v` for every finite generating set.

**Why it is so.** In a tree everybody passes the coin towards the root, and a place gets the coins of all places that lie behind it. In `SL_n(R)` one can do the same with the size of matrices. Say that `h` lies *behind* `g` if the matrix `h` is about as large as the product of the sizes of `g` and of `g^{-1}h`, and if this holds also for the matrices of all minors. Two things are needed.

- *Many places lie behind `g`.* There are finitely many elements `u`, such that for all `g` and `b` at least one of the products `g·u·b` lies behind `g`. So a fixed share of all places at distance at most `r` lies behind `g`, if one allows a bounded detour.
- *Few places lie before `h`.* If `h` lies behind `g`, then `g` is near a flat piece of dimension `n-1` that depends only on `h`. (In the tree this is the path from the root to `h`.) At most about `r^{n-1}` places in reach lie near a flat piece.

So everybody can get at least the share `1/r^{n-1}` of all coins in reach, up to a constant. This does not change the rate.

**Status.** One reader, who had not seen the work before, checked the theorem and its proof line by line and wrote "correct after repairs"; the repairs concerned this page, not the proof. The repaired version, with the inequality for `β(r)` in part 1, has not been read again.

**Open.**

1. Is `γ = v` for every infinite, finitely generated linear group over *any* field, if it has no nontrivial amenable normal subgroup? The proof uses finitely many absolute values such that only finitely many elements of the group are bounded for all of them. For `SL_3(Z[x])` there are no such absolute values. The reader of this page believes to have a proof that the answer is yes all the same. It has not been written out or checked, and we do not continue it here.
2. Let `n ≥ 3`. Is the factor `(r+1)^{n-1}` in part 1 necessary? Does everybody get a fixed share of all coins in reach in `SL_3(Z)`? For `n = 2` this is so, because the groups in part 1 are then hyperbolic. In part 2 some factor of this kind is necessary: `F_2 × F_2` has `m(r) = 3^r`, but its balls have about `(8/3)·r·3^r` elements.

**Where it comes from.** Most of part 1 is in the literature in other words. Abels, Margulis and Soifer (*Semigroups containing proximal linear maps*, Israel J. Math. 91 (1995)) found that finitely many connecting elements are enough. Quint (*Divergence exponentielle des sous-groupes discrets en rang supérieur*, Comment. Math. Helv. 77 (2002), Propositions II.3.1, II.3.4 and II.3.7) proved, for discrete Zariski dense subgroups over one local field, that `g` and `b` can be found again from the product `g·u·b`, up to finitely many choices, if one knows their sizes. Together with the counting Lemma 1 this gives part 1. New here are the connection with `m(r)`, a short proof with minors for `SL_n(R)`, and the use of several absolute values at once in part 2.

That these ideas give `γ = v` for `SL_3(Z)` was found by the third reader of the page on coins (reader a506f3a). The remark on the regular growth of the balls is due to the reader of this page. We found no earlier work on the rate `γ` (search of 2026-12-16; MathSciNet was not used).

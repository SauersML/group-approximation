---
rg: 2
id: general-type-hyperbolic-actions-are-monotileable-proof
kind: route
title: Either some nontrivial element is trivial on an open part of the limit set, or two long loxodromics complete any finite set to a tile
target: general-type-hyperbolic-actions-are-monotileable
requires: [micro-supported-groups-are-monotileable]
---
Write Ḡ = G/K. This group acts faithfully on Λ.

**Step 0: extensions (Chou).** *If K and Ḡ are monotileable, so is G.* Let F ⊂ G be finite. Let T̄ be a finite tile of Ḡ that contains the image of F, let S ⊂ G be a set of representatives of T̄, and let C ⊂ G be a set of representatives of a set of centres of T̄. The finitely many k in K with ks in F for some s in S lie in a finite tile T_K of K, say K = ⊔ eT_K, e in E. Then T = T_KS contains F, and G = ⊔_{c,s} csK = ⊔_{c,s} cKs = ⊔_{c,e} ceT.

So it is enough to show that Ḡ is monotileable.

**Step 1: facts about the limit set.** For a loxodromic h let h⁺ and h⁻ be its attracting and repelling fixed points. If O is a neighbourhood of h⁻ and U one of h⁺ in ∂X, then hⁿ(∂X \ O) ⊂ U for all large n; this holds also if X is not proper (Hamann, [arXiv 1301.6513](https://arxiv.org/abs/1301.6513), Section 3). The boundary ∂X is metrizable. We use:

(A) Λ is infinite and has no isolated points, and for nonempty open subsets U, V of Λ there is a loxodromic h in G with h⁺ in U and h⁻ in V.

This is Theorems 2.6 and 2.9 with Corollary 3.5 in Hamann, *Group actions on metric spaces: fixed points and free subgroups* (arXiv 1301.6513), for all geodesic hyperbolic spaces and all groups.

(B) The set {d(o, ko) : k in K} is bounded, for every o in X. Indeed all k in K fix three distinct points of ∂X. A coarse centre m of these three points is moved by at most a constant that depends only on X. So d(o, ko) ≤ 2d(o, m) + const.

**Step 2: some nontrivial element of Ḡ is trivial on a nonempty open subset O of Λ.** Then the action of Ḡ on Λ is micro-supported. Let U be a nonempty open subset of Λ, and let g ≠ 1 in Ḡ be the identity on O. By (A) there is a loxodromic h with h⁻ in O and h⁺ in U. For n large hⁿ(Λ \ O) ⊂ U. The element hⁿgh⁻ⁿ is nontrivial and is the identity on hⁿO, which contains Λ \ U. So it is supported in U. As Λ is a Hausdorff space and Ḡ acts faithfully, Ḡ is monotileable by `micro-supported-groups-are-monotileable`.

**Step 3: every nontrivial element of Ḡ has a fixed point set with empty interior in Λ.** Fix o in X. For x, y in Ḡ let d(x, y) be the infimum of the distances d(go, ho) over all representatives g of x and h of y. Since K is normal, this is a left-invariant pseudometric on Ḡ. By (B) it differs by a bounded amount from d(go, ho) for any choice of representatives: if g is replaced by gk, the point go moves by d(ko, o). Put |x| = d(1, x) and

(x|y)_w = ½( d(x, w) + d(y, w) − d(x, y) ), (x|y) = (x|y)_1.

So there is δ ≥ 0 with

(1) (x|y)_w ≥ min( (x|u)_w, (u|y)_w ) − δ for all x, y, u, w in Ḡ.

By invariance (gx|gy)_{gw} = (x|y)_w. Changing the base point w to w' changes the product by at most d(w, w').

Let F ⊂ Ḡ be finite, with 1 in F. Loxodromic elements of G act on Λ through Ḡ, and we use the same letter for their images. *We choose loxodromic h_1, h_2* such that

- (a) h_1⁻ ≠ h_2⁻ and h_1⁺ ≠ h_2⁺;
- (b) bh_i⁺ ≠ h_j⁺ for all b ≠ 1 in FF⁻¹ and all i, j in {1, 2};
- (c) t⁻¹h_i⁺ ≠ h_j⁻ for all t in F and all i, j in {1, 2}.

This is possible. The points of Λ that are fixed by some b ≠ 1 in FF⁻¹ form a closed set with empty interior. Choose p_1 outside this set, and then p_2 outside this set and outside the finite set FF⁻¹p_1. Since FF⁻¹ is closed under inverses and contains 1, we get p_1 ≠ p_2 and bp_i ≠ p_j for all b ≠ 1 in FF⁻¹ and all i, j. Next choose two different points q_1, q_2 of Λ outside the finite set of all t⁻¹p_i, t in F. Conditions (a), (b), (c) hold for the points p_i and q_i in place of h_i⁺ and h_i⁻, hence also for all points close to them, and by (A) there are h_1, h_2 with h_i⁺ close to p_i and h_i⁻ close to q_i.

Two sequences in X that converge to different points of ∂X have bounded Gromov products, and by (B) the products formed with d differ from those in X by a bounded amount. So by (a), (b), (c) there is a number M, at least 1, such that for all n ≥ 1 the elements z_1 = h_1ⁿ and z_2 = h_2ⁿ satisfy

- (P1) (z_1⁻¹|z_2⁻¹) ≤ M and (z_1|z_2) ≤ M;
- (P2) (bz_i|z_j) ≤ M for all b ≠ 1 in FF⁻¹ and all i, j;
- (P3) (t⁻¹z_i|z_j⁻¹) ≤ M for all t in F and all i, j;
- (P4) |b| ≤ M for all b in F ∪ FF⁻¹.

Since |h_iⁿ| → ∞ we can fix n such that L := min(|z_1|, |z_2|) > 10(M + δ). Put

T = F ∪ {z_1, z_2}.

By (P4) and (P1) these |F| + 2 elements are distinct. *We show that T is a tile of Ḡ.*

**Good positions.** Let x be in Ḡ. By (1) and (P1) one of (x⁻¹|z_1⁻¹) and (x⁻¹|z_2⁻¹) is at most M + δ. Choose such an index i; call i *good for x*, and let g = xz_i⁻¹. So x = gz_i lies in gT. Let j be the other index. Then

- (2) |g| = |x| + |z_i| − 2(x⁻¹|z_i⁻¹) ≥ |x| + L − 2M − 2δ, and (g⁻¹|z_i) = |z_i| − (x⁻¹|z_i⁻¹) ≥ L − M − δ. Here (x⁻¹|z_i⁻¹) = (1|g)_x and (g⁻¹|z_i) = (1|x)_g.
- (3) (g⁻¹|z_j) ≤ M + δ, by (1), (P1) and (2), because L − M − δ > M + δ. So |gz_j| = |g| + |z_j| − 2(g⁻¹|z_j) ≥ |g| + L − 2M − 2δ, and for y = gz_j we get (y⁻¹|z_j⁻¹) = |z_j| − (g⁻¹|z_j) ≥ L − M − δ. Here (y⁻¹|z_j⁻¹) = (1|g)_y.
- (4) every element of gT other than x has length more than |x| + 1. For gz_j this follows from (2) and (3), and for gt with t in F from |gt| ≥ |g| − M.

**The tiling.** Choose a well-ordering of Ḡ in which x comes before y whenever ⌊|x|⌋ < ⌊|y|⌋. Go through the elements in this order. If x already lies in one of the chosen translates of T, do nothing. Otherwise choose i good for x and add the translate xz_i⁻¹T. In the end every element is covered. We have to show that a new translate gT, with g = xz_i⁻¹, is disjoint from each earlier one g'T, with g' = x'z_{i'}⁻¹ and i' good for x'.

Suppose y = gt = g't' with t, t' in T. Then g ≠ g', and t ≠ z_i, since x does not lie in g'T. Also t' ≠ z_{i'}: otherwise y = x', and by (4) |x'| > |x| + 1, but x' comes before x, so |x'| < |x| + 1. There remain three cases.

- *t and t' lie in F.* Then b = g'⁻¹g = t't⁻¹ is a nontrivial element of FF⁻¹. By (2) (1|gz_i)_g ≥ L − M − δ. As d(g, g') = |b| ≤ M, this gives (g'⁻¹|bz_i) = (1|gz_i)_{g'} ≥ L − 2M − δ. By (2) for g' also (g'⁻¹|z_{i'}) ≥ L − M − δ. By (1), (bz_i|z_{i'}) ≥ L − 2M − 2δ > M. This contradicts (P2).
- *One of them lies in F and the other does not*, say t in F and t' = z_j with j ≠ i'; the other case is symmetric. By (3) for g', (y⁻¹|z_j⁻¹) ≥ L − M − δ. By (2), (1|gz_i)_g ≥ L − M − δ, and d(g, y) = |t| ≤ M, so (y⁻¹|t⁻¹z_i) = (1|gz_i)_y ≥ L − 2M − δ. By (1), (t⁻¹z_i|z_j⁻¹) ≥ L − 2M − 2δ > M. This contradicts (P3).
- *Neither lies in F*, so t = z_j with j ≠ i and t' = z_{j'} with j' ≠ i'. By (3), (y⁻¹|z_j⁻¹) and (y⁻¹|z_{j'}⁻¹) are at least L − M − δ. If j ≠ j', then (1) gives (z_1⁻¹|z_2⁻¹) ≥ L − M − 2δ > M, which contradicts (P1). So j = j' and g = yz_j⁻¹ = g', a contradiction.

So Ḡ is the disjoint union of the chosen translates of T, and T contains F. ∎

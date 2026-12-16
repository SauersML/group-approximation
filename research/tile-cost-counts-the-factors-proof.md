---
rg: 2
id: tile-cost-counts-the-factors-proof
kind: route
title: Every factor spoils at most one direction, and every extra element is thin in one direction of a cube
target: tile-cost-counts-the-factors
requires:
  - general-type-hyperbolic-actions-are-monotileable
  - groups-with-hyperbolic-quotients-have-cheap-tiles
---

A tile is a finite set `T ⊂ G` such that `G` is a disjoint union of left translates `cT`. If `T` is a tile, so is `Tg` for every `g ∈ G`.

## Step 1. Long elements in one factor

Let `H = Γ/K` be in `𝓗`, with limit set `Λ`. We use two facts from Steps 1 and 3 of the proof of `general-type-hyperbolic-actions-are-monotileable`.

(A) `Λ` is infinite without isolated points, and for nonempty open `U, V ⊆ Λ` there is a loxodromic `h` with `h⁺ ∈ U` and `h⁻ ∈ V`.

(B) There are a left-invariant pseudometric `d` on `H`, which differs by a bounded amount from the distance of orbit points in the hyperbolic space, and a number `δ ≥ 0`, such that with `|x| = d(1, x)`, `(x|y)_w = ½(d(x,w) + d(y,w) − d(x,y))` and `(x|y) = (x|y)_1`

(1) `(x|y) ≥ min((x|u), (u|y)) − δ` for all `x, y, u ∈ H`.

By invariance, `(bx|by) = (x|y)_{b⁻¹}`, and this differs from `(x|y)` by at most `|b|`. If `g = xz⁻¹`, then directly from the definition

(2) `(x⁻¹|z⁻¹) + (g⁻¹|z) = |z|`, `|g| = |x| + |z| − 2(x⁻¹|z⁻¹)` and `|x| = |g| + |z| − 2(g⁻¹|z)`.

Acylindrically hyperbolic groups without nontrivial finite normal subgroups are in `𝓗`: this is Lemma 1 in the proof of `groups-with-hyperbolic-quotients-have-cheap-tiles`. It also shows that the kernel on `Λ` is trivial.

**Lemma 1.** *Let `𝓑 ⊂ H` be finite with `1 ∈ 𝓑 = 𝓑⁻¹`, and `n ≥ 1`. There is `M ≥ 1` such that for every `ℓ` there are `z_1, …, z_n ∈ H` with the following properties. Let `Z` be the list of the `2n` elements `z_1, z_1⁻¹, …, z_n, z_n⁻¹`.*

- (P1) `(bz|z') ≤ M` for all `b ∈ 𝓑` and all members `z, z'` of the list `Z`, except if `b = 1` and `z, z'` are the same member;
- (P2) `|b| ≤ M` for all `b ∈ 𝓑`;
- (P3) `|z_i| ≥ ℓ` for all `i`.

*Proof.* The points of `Λ` that are fixed by some `b ≠ 1` in `𝓑` form a closed set with empty interior, by the definition of `𝓗`. Choose `y_1, …, y_{2n} ∈ Λ` one after the other outside this set, and `y_j` also outside the finite set of all `by_i`, `b ∈ 𝓑`, `i < j`. As `𝓑 = 𝓑⁻¹`, we get `by_i ≠ y_j` for all `b, i, j`, except if `b = 1` and `i = j`. This stays true if the points are moved a little. By (A) there are loxodromic `h_i` with `h_i⁺` close to `y_{2i−1}` and `h_i⁻` close to `y_{2i}`, for `i = 1, …, n`, such that the `2n` points `h_i^±` have the same property. Sequences that converge to different points of the boundary have bounded Gromov products. So there is `M` such that (P1) and (P2) hold for `z_i = h_i^N`, for all `N ≥ 1`. Now take `N` large. ∎

## Step 2. The tile

Let `G = H_1 × … × H_n` with all `H_s ∈ 𝓗`, and `F ⊂ G` finite and nonempty. Replacing `F` by some `Fg` we may assume `1 ∈ F`. A lower index `s` means the `s`-th coordinate, or a number measured in `H_s`, so `|x|_s = |x_s|` and `(x|y)_s = (x_s|y_s)`. Let `𝓑 = FF⁻¹`; it contains `F` and `F⁻¹`. Apply Lemma 1 in every `H_s` to the image of `𝓑`, with the same number `n`. Take the largest `M` and the largest `δ` for all factors, and put

    M' = 3(M + δ),   ℓ > 20(M + δ).

We get elements `z_i = (z_{i,1}, …, z_{i,n}) ∈ G`, `i = 1, …, n`. Let `T = F ∪ {z_1, …, z_n}`. By (P1), (P2) and (P3) it has `|F| + n` elements.

**Bad indices.** The index `i` is *bad for* `x ∈ G` *in coordinate* `s` if `(x⁻¹|z_i⁻¹)_s > M'`. By (1) and (P1), for every `x` and `s` at most one index is bad. Call `x` *good* if some index is bad for `x` in no coordinate, and *bad* otherwise. There are `n` indices and `n` coordinates. So if `x` is bad, then in every coordinate exactly one index is bad.

**Lemma 2.** *If `x` is bad and `b ≠ 1` lies in `𝓑`, then `xb` is good.*

*Proof.* Choose `s` with `b_s ≠ 1`. Let `i` be the bad index for `x` in coordinate `s`. Then `(b⁻¹x⁻¹|b⁻¹z_i⁻¹)_s > M' − M`. If `j` were bad for `xb` in coordinate `s`, then `(b⁻¹x⁻¹|z_j⁻¹)_s > M'`, and by (1) `(b⁻¹z_i⁻¹|z_j⁻¹)_s > M' − M − δ > M`, against (P1). So in coordinate `s` no index is bad for `xb`, and at most `n − 1` indices are bad for `xb` in some coordinate. ∎

**The copy at x.** For good `x` choose an index `i` that is bad in no coordinate, and put `r(x) = z_i`, `c(x) = xz_i⁻¹`. For bad `x` put `r(x) = 1`, `c(x) = x`. In both cases `x = c(x)r(x) ∈ c(x)T`.

For each coordinate `s` define a member `e_s` of the list `Z` of `H_s`: if `x` is good, `e_s = z_{i,s}` with the chosen `i`; if `x` is bad, `e_s = z_{j,s}⁻¹` with the bad index `j` in coordinate `s`. Write `c = c(x)`. Then

(3) `(c⁻¹|e_s)_s > M'` for all `s`.

For bad `x` this is the definition, and for good `x` it is at least `ℓ − M'` by (2). If `t = z_j ∈ T` and `t ≠ r(x)`, then `z_{j,s}` and `e_s` are different members of the list, so by (1), (P1) and (3) `(c⁻¹|z_j)_s ≤ M + δ`. With (2) we get for `w = cz_j`

(4) `|w|_s ≥ |c|_s + ℓ − 2M − 2δ` and `(w⁻¹|z_j⁻¹)_s ≥ ℓ − M − δ`, for all `s`.

**Lemma 3.** *Suppose that `w = c(x)t = c(x')t'` with `t, t' ∈ T`, `t ≠ r(x)`, `t' ≠ r(x')`. Then `c(x) = c(x')`.*

*Proof.* Write `c = c(x)`, `c' = c(x')`, and `e_s`, `e'_s` for the members that belong to `x` and `x'`. Suppose `c ≠ c'`.

*Both `t, t' ∈ F`.* Then `b = c'⁻¹c = t't⁻¹ ≠ 1` lies in `𝓑`. Choose `s` with `b_s ≠ 1`. By (3) `(c'⁻¹|be_s)_s = (bc⁻¹|be_s)_s > M' − M` and `(c'⁻¹|e'_s)_s > M'`. So `(be_s|e'_s)_s > M' − M − δ > M`, against (P1).

*One in `F`*, say `t ∈ F` and `t' = z_j`. By (4) `(w⁻¹|z_j⁻¹)_s ≥ ℓ − M − δ > M'` for all `s`. By (3), and as `w⁻¹ = t⁻¹c⁻¹`, `(w⁻¹|t⁻¹e_s)_s > M' − M`. So `(t⁻¹e_s|z_j⁻¹)_s > M' − M − δ > M` for all `s`. If `x` is good, `e_s = z_{i,s}` is a different member of the list than `z_{j,s}⁻¹`, against (P1). If `x` is bad, `t ≠ r(x) = 1`, and we get a contradiction to (P1) for a coordinate `s` with `t_s ≠ 1`.

*None in `F`*, so `t = z_j` and `t' = z_{j'}`. By (4) and (1) `(z_j⁻¹|z_{j'}⁻¹)_s ≥ ℓ − M − 2δ > M`. So `j = j'` by (P1), and `c = wz_j⁻¹ = c'`. ∎

**Lemma 4.** *Put `h(x) = |x|_1` for good `x` and `h(x) = |x|_1 − M − 2` for bad `x`. If `y = c(x)t` with `t ∈ T`, `t ≠ r(x)`, then `h(y) > h(x) + 1`.*

*Proof.* Let `x` be good and `c = c(x) = xz_i⁻¹`. By (2) `|c|_1 ≥ |x|_1 + ℓ − 2M'`. If `t ∈ F`, then `|y|_1 ≥ |c|_1 − M`, and if `t = z_j`, then `|y|_1 ≥ |c|_1` by (4). So `h(y) ≥ |x|_1 + ℓ − 2M' − 2M − 2 > |x|_1 + 1`. Let `x` be bad, so `c(x) = x`. If `t ∈ F`, then `t ≠ 1`, so `y = xt` is good by Lemma 2, and `h(y) = |y|_1 ≥ |x|_1 − M = h(x) + 2`. If `t = z_j`, then `h(y) ≥ |x|_1 + ℓ − 3M − 2δ − 2 > h(x) + 1` by (4). ∎

**The tiling.** The numbers `h(x)` are bounded from below. So there is a well-ordering of `G` in which `x` comes before `y` whenever `⌊h(x)⌋ < ⌊h(y)⌋`. Go through all `x ∈ G` in this order. If `x` is already covered, do nothing. Otherwise add the copy `c(x)T`, and call `x` its *root*. In the end all of `G` is covered. Let `x ≠ x'` be two roots, and suppose that `w = c(x)t = c(x')t'` with `t, t' ∈ T`.

- *`t = r(x)`.* Then `w = x ≠ x'`, so `t' ≠ r(x')`, and `h(x) > h(x') + 1` by Lemma 4. So `x'` came before `x`, and `x ∈ c(x')T` was covered when its turn came, a contradiction. The case `t' = r(x')` is the same.
- *`t ≠ r(x)` and `t' ≠ r(x')`.* By Lemma 3 `c(x) = c(x')`. So `x` lies in `c(x')T` and is not its root, and `h(x) > h(x') + 1` by Lemma 4. In the same way `h(x') > h(x) + 1`, a contradiction.

So the copies are disjoint, and `T` is a tile. This proves part 1. ∎

## Step 3. Infinite sums and arbitrary kernels

**Infinite sums, upper bound.** Let `G` be the direct sum of infinitely many groups from `𝓗`, and `F ⊂ G` a set of `m ≥ 2` elements. Different elements of `F` differ in some coordinate. Choose coordinates one after the other, each one such that it separates two elements of `F` that the earlier ones do not separate. Each choice increases the number of classes, so after `n ≤ m − 1` choices all elements of `F` are separated. Let `π: G → G'` be the projection to the product of these `n` factors. It is injective on `F`. By part 1 `π(F)` lies in a tile `T'` of `G'` with `m + n` elements. Let `T ⊇ F` contain exactly one preimage of each element of `T'`. If `C'` is a set of centres for `T'`, then `G` is the disjoint union of the sets `cT`, `c ∈ π⁻¹(C')`. So `f_G(m) ≤ m + n ≤ 2m − 1`.

**Part 4.** Let `G/K = H_1 × … × H_n`, let `F ⊂ G` have `m ≥ 2` elements, with `1 ∈ F`, and let `Δ = |FF⁻¹ ∩ K| − 1 ≤ m(m − 1)`. Take `L = n + max(1, 2Δ)` elements `z_1, …, z_L` in place of `n`, that is, apply Lemma 1 with `L` in every factor to the images of `FF⁻¹`, and lift the elements of `G/K` to `G`. Every `x ∈ G/K` has at least `L − n = max(1, 2Δ)` indices that are bad in no coordinate, so all `x` are good, and (3), (4), Lemma 3 and Lemma 4 hold in `G/K` for every choice of such an index, with the same proofs. Now Steps 4 and 5 of the proof of `groups-with-hyperbolic-quotients-have-cheap-tiles` apply, with `|x|_1` in place of `|x|` and `L − n` in place of `L − 1`: they use only that every `x` has at least `max(1, 2Δ)` good indices, that all elements of a copy other than the one over `x` lie further out by more than 1, which is Lemma 4, and Lemma 2 there, which is Lemma 3 here. So `F ∪ {z_1, …, z_L}` is a tile, and it has at most `m + n + 2m(m − 1) = 2m^2 − m + n` elements. ∎

## Step 4. The lower bound

Let `N = ⊕_{s ∈ S} H_s` be normal in `G`, let conjugation by elements of `G` permute the `H_s`, and let `a_s ∈ H_s` have infinite order. For `r ≥ 1` put

    D_r(a) = {a^j : 0 ≤ j < r} ∪ {a^{rj} : 1 ≤ j ≤ r}.

This set has `2r` elements, 1 is one of them, and every `a^d` with `|d| < r^2` is a quotient of two of its elements: for `1 ≤ d < r^2` let `j = ⌈d/r⌉`; then `1 ≤ j ≤ r`, `0 ≤ rj − d < r`, and `a^d = a^{rj}(a^{rj−d})⁻¹`.

**Lemma 5.** *Let `S_0 ⊆ S` be finite, `s_0 ∈ S_0`, and `r_s ≥ 1` for `s ∈ S_0`. Let `F` be a finite set of `m` elements in the direct sum `A` of the infinite cyclic groups `⟨a_s⟩`, `s ∈ S_0`, that contains all `D_{r_s}(a_s)`. Suppose that `T = F ∪ {z_1, …, z_k}` is a tile of `G` and `k < |S_0|`. Then there are `s_1, …, s_k ∈ S_0` with*

    1 ≤ m/r_{s_0}^2 + Σ_{i=1}^k 1/r_{s_i}^2.

*Proof.* Let `G = ⊔_{c ∈ C} cT`. If `c, c' ∈ C` are different, then `c⁻¹c' ∉ FF⁻¹`. In particular

(5) `c⁻¹c' = a_s^d` with `s ∈ S_0`, `|d| < r_s^2` is possible only for `d = 0`.

For each `i` the map `s ↦ s'` with `H_{s'} = z_i⁻¹H_sz_i` is a permutation of `S`. Choose `s_1, …, s_k ∈ S_0` one after the other such that `H_{s_0}, z_1⁻¹H_{s_1}z_1, …, z_k⁻¹H_{s_k}z_k` are different summands of `N`. This is possible, since at the choice of `s_i` at most `i ≤ k < |S_0|` elements of `S_0` are forbidden. (The `s_i` themselves need not be different.) Let `E_s = {a_s^j : 0 ≤ j < r_s^2}` and

    W = {e_0 · z_1⁻¹e_1z_1 · … · z_k⁻¹e_kz_k : e_i ∈ E_{s_i} for i = 0, …, k}.

The factors commute and lie in different summands. So `W` is a box with `k + 1` directions, and `|W| = Π_i r_{s_i}^2`.

*The part `W ∩ Cz_i`.* Let `w = cz_i` and `w' = c'z_i` be two of its elements that differ only in the direction `i`, with `e_i` and `e'_i`. Then `c⁻¹c' = z_iw⁻¹w'z_i⁻¹ = e_i⁻¹e'_i`, and by (5) `c = c'`. So each line of `W` in the direction `i` contains at most one element of `Cz_i`, and `|W ∩ Cz_i| ≤ |W|/r_{s_i}^2`.

*The part `W ∩ Ct` with `t ∈ F`.* Let `w = ct` and `w' = c't` differ only in the direction 0. Then `c⁻¹c' = tw⁻¹w't⁻¹ = t e_0⁻¹e'_0 t⁻¹ = e_0⁻¹e'_0`, since `t` lies in the abelian group `A`. By (5) `c = c'`. So `|W ∩ Ct| ≤ |W|/r_{s_0}^2`.

As `W` is the union of these `m + k` parts, the inequality follows. ∎

*`S` with `n` elements.* Let `S_0 = S` and all `r_s = r`. The sets `D_r(a_s)` together have `1 + n(2r − 1)` elements. Let `1 + n(2r − 1) ≤ m ≤ r^2 − n`, and let `F ⊂ A` have `m` elements and contain all `D_r(a_s)`. Suppose that `F` lies in a tile with at most `m + n − 1` elements. By Lemma 5, with `k ≤ n − 1`, `r^2 ≤ m + k ≤ m + n − 1 < r^2`, a contradiction. So `f_G(m) ≥ m + n`. For `r = 2n + 1` the condition on `m` is `4n^2 + n + 1 ≤ m ≤ 4n^2 + 3n + 1`. For `r ≥ 2n + 1` the intervals for `r` and `r + 1` leave no gap, because `1 + n(2r + 1) ≤ r^2 − n + 1`, that is, `r(r − 2n) ≥ 2n`. So all `m ≥ 4n^2 + n + 1` occur.

*`S` infinite.* Let `m` be large and `k = ⌊m^{2/3}/4⌋`. Take `S_0` with `k + 1` elements, `s_0 ∈ S_0`, `r_{s_0} = ⌈√(2m)⌉ + 1`, and `r_s = ⌈√(2k)⌉` for the other `s`. The sets `D_{r_s}(a_s)` together have at most `2r_{s_0} + 2k(√(2k) + 1)` elements. As `2k√(2k) ≤ 2√2 · m/8 < 0.36m`, this is less than `m` for large `m`. So there is `F ⊂ A` with `m` elements that contains them. If `F` lies in a tile with at most `m + k` elements, Lemma 5 gives `1 ≤ m/r_{s_0}^2 + k/(2k) < 1/2 + 1/2` (also if some `s_i = s_0`, since `k ≤ m`), a contradiction. So `f_G(m) ≥ m + k + 1 > m + m^{2/3}/4`. ∎

Parts 1 and 2 give part 3, since loxodromic elements have infinite order.

## Step 5. The consequences

*Right-angled Artin groups.* Let `Γ` be the graph. The group is the direct product of the groups that belong to the connected components of the complementary graph. A component with one vertex gives an infinite cyclic factor in the centre. Now take a component with at least two vertices. If its own graph is not connected, the group is a free product of two nontrivial torsion-free groups, and it acts acylindrically and with general type on the Bass–Serre tree. If its graph is connected, the group acts acylindrically and with general type on the extension graph (Kim and Koberda, *The geometry of the curve graph of a right-angled Artin group*, Internat. J. Algebra Comput. 24 (2014)). So in both cases it is acylindrically hyperbolic. It has no torsion, hence no nontrivial finite normal subgroup, and it has trivial centre. So if the centre of the whole group is trivial, part 3 applies. If not, the centre is an infinite abelian normal subgroup, and part 3 of `groups-with-hyperbolic-quotients-have-cheap-tiles` applies.

*The wreath product.* `F_2 ≀ Z` is generated by three elements. Its subgroup `N`, the direct sum of the conjugates of `F_2`, satisfies the assumption of part 2 with infinite `S`. Let `A` be an amenable normal subgroup. The image of `A ∩ N` in every summand is an amenable normal subgroup of a free group of rank 2, so it is trivial, and `A ∩ N = 1`. So `A` and `N` commute. An element that commutes with all of `N` maps every summand to itself, so it lies in `N`, and the centre of `N` is trivial. So `A = 1`.

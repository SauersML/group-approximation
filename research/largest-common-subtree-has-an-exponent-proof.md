---
rg: 2
id: largest-common-subtree-has-an-exponent-proof
kind: route
title: "Cut the common subtree into batches of constant size: no small pair of regions can hold a batch, so the count is a multiplicative cascade; for the coalescent every matching loses a constant factor at a positive share of the scales"
target: largest-common-subtree-has-an-exponent
requires: []
---

Notation as in the claim. `log` is the natural logarithm. `|F|` is the frequency of a set `F ⊂ N` of labels (its asymptotic density), `|A|` the number of elements of a finite set `A`. An *agreement set* is a finite `A ⊂ N` on which `T_1` and `T_2` induce the same rooted tree; subsets of agreement sets are agreement sets. A finite set is an agreement set as soon as all its triples are, since a rooted binary tree is determined by its rooted triples `ij|k` ("`i` and `j` separate later than `k`").

## 0. The model

`ν ≠ 0` is a measure on `[1/2,1)`, the law (or intensity) of the larger share when a block splits. We assume

- (E) `∫ [-s log s - (1-s) log(1-s)] ν(ds) < ∞`;
- (J) with `Λ` = image of `s ν(ds)` under `x = -log s` plus image of `(1-s) ν(ds)` under `x = -log(1-s)`, there are `C, z_0 > 0` with `∫_(0,z] x Λ(dx) ≤ C z Λ((z,∞))` for `0 < z ≤ z_0`.

`T` is the genealogical tree of the homogeneous fragmentation `Π = (Π(t))` of `N` with binary splitting measure `ν` and without erosion (J. Bertoin, *Random Fragmentation and Coagulation Processes*, 2006, chapter 3). The law of `T` is invariant under permutations of the labels, and `T` restricted to `[n]` is the random cladogram with `n` leaves.

*Examples.* Since `Λ((z,∞)) ≥ Λ([log 2,∞)) > 0`, condition (J) holds for every finite `ν`. For `ν(ds) = s^β (1-s)^β ds`, `β > -2` (Aldous's beta-splitting trees), the density of `Λ` at 0 is of order `x^β`, and (E) and (J) hold. The case `β = -3/2` is the uniform cladogram and `β = 0` is the coalescent (Yule–Harding) cladogram.

For labels `x ≠ y` let `F(x|y)` be the block that contains `x` just after `x` and `y` separate, and `cl(x∧y) = F(x|y) ⊔ F(y|x)` the block just before. We use these standard facts.

- **(Fresh)** Given `F = F(x|y)`, the tree `T|F`, relabelled by the increasing map `F -> N`, has the law of `T`. The same holds for the blocks present at a stopping time, and for blocks frozen at individual stopping times (stopping lines); different blocks are then independent. *Consequence:* let `T_1, T_2` be independent, `F_i` such a block of `T_i`, `J = F_1 ∩ F_2`. Given `(F_1,F_2)`, the relabelled pair `(T_1|J, T_2|J)` has the law of `(T_1,T_2)`. (Restrict a fresh copy to a set that is independent of it.) Given the frequencies, the labels other than those used in the definition lie in `J` independently with probability `|F_1||F_2|`.
- **(Tagged block)** The block of a fixed label `c` has frequency `exp(-ξ_t)`, where `ξ` is a subordinator without drift and with Lévy measure `Λ`. By (E) its mean is finite. The block that is followed by always going to the larger child has frequency `exp(-ξ^h_t)`, where `ξ^h` has as Lévy measure `Λ_h` the image of `ν` under `-log s`. On `(0, log 2)` we have `Λ = e^(-x) Λ_h`, and `Λ((z,∞))` is at most a constant times `Λ_h((z,∞))` for small `z`, since it differs from `∫_(x>z) e^(-x) Λ_h(dx)` by the constant `∫ (1-s) ν(ds)`. So (J) holds for `Λ_h` too, with other constants.

**Lemma 1.** *Let `ξ` be a driftless subordinator with (J). There are `c, z_1 > 0` such that for `z ≤ z_1`, `b > 0`: the sum of the jumps of size at most `z` between two successive jumps larger than `z` (or before the first one) is at least `bz` with probability at most `2e^(-cb)`.*

*Proof.* The time between large jumps is exponential with rate `λ = Λ((z,∞))` and independent of the small jumps. For `θ = min(1, 1/(4C))`, `∫_(0,z] (e^(θx/z) - 1) Λ(dx) ≤ (2θ/z) ∫_(0,z] x Λ(dx) ≤ λ/2`. So the sum `S` satisfies `E e^(θS/z) ≤ E e^(λτ/2) = 2` with `τ` exponential of rate `λ`. QED

**Lemma 2 (first moment, known).** `P(C_n ≥ k) ≤ (2e²n/k²)^k`.

*Proof.* A labelled tree shape with `k` leaves has at least `k!/2^(k-1)` relabelled copies, all of the same probability. So two independent trees agree on `[k]` with probability at most `2^(k-1)/k!`. Multiply by `binom(n,k) ≤ n^k/k!` and use `k! ≥ (k/e)^k`. QED

Let `q(n)` be the largest `k` with `P(C_n ≥ k) ≥ 1/4`. It is nondecreasing in `n`, `q(n) ≥ 1`, and `q(n) ≤ 4√n` for large `n`.

## 1. Batches

Let `A` be an agreement set with `K` elements, `t` the tree induced on it, and `2 ≤ g ≤ K`. Call a node of `t` *heavy* if at least `g` leaves of `t` are above it. Let `u_1, ..., u_M` be the heavy nodes without a heavy child. They are pairwise incomparable, and each has between `g` and `2g-2` leaves above it. There are `M-1` heavy nodes with two heavy children. The other heavy nodes have exactly one heavy child; they form at most `2M-1` maximal chains, since below each chain (away from the root) there is another heavy node of the first two kinds. The light child of a chain node has fewer than `g` leaves. Go along each chain, from the root side, and cut it into *segments* `w_1, ..., w_r` whose light children have together between `g` and `2g-2` leaves; less than `g` leaves per chain are left over.

*Pieces* are the `u_i` and the segments. **There are at least `K/(4g)` pieces:** the light children of chain nodes have together at least `K - 2gM` leaves, so there are at least `(K - 2gM - 2gM)/(2g)` segments, hence at least `max(M, K/(2g) - M) ≥ K/(4g)` pieces.

*Regions.* In `T_i`, `i = 1,2`, the piece `u = a∧b` (with `a,b ∈ A`) has the region `cl_i(a∧b)`. For a segment let `v` be the heavy child of `w_r`, `a` a leaf above the light child of `w_1`, and `c, d` leaves that separate at `v`. So `w_1 = a∧c`. Its region is `R_i(a;c,d) = cl_i(a∧c) \ cl_i(c∧d)`. All this is determined by triples in `A`. So for both `i` the leaves of the piece lie in its region, and regions of different pieces are disjoint. (A node `u_i` lies above `v` or is incomparable to `w_1`; of two segments one lies above the `v` of the other, or they are incomparable.)

**Lemma 3 (pieces are compatible).** *For each piece `j` let `E^i_j` be a block `F_i(·|·)` contained in the region of `j` in `T_i`, and `B_j ⊂ E^1_j ∩ E^2_j` an agreement set. Then `∪ B_j` is an agreement set.*

*Proof.* We check triples. Three labels in one `B_j`: clear. Two labels `k,k'` in `B_j` and `l` outside: `E^i_j` is a block that contains `k,k'` and not `l`, so `kk'|l` in both trees. Three labels in different pieces: we show that the triple does not change when a label `x` is replaced by another label `y` of the same region `R` and the others, `z` and `z'`, are not in `R`. Then we may replace all three by leaves in `A`, where the trees agree. If `R = cl(u)`, this is clear. Let `R = cl(w_1) \ cl(v)`. If `z,z'` are both outside `cl(w_1)`, it is clear. If `z ∈ cl(v)` and `z' ∉ cl(w_1)`, the triple is `xz|z'` for every `x ∈ R`. If both are in `cl(v)`, it is `zz'|x`. QED

**Lemma 4 (small regions are not crowded).** *Let `0 < δ < 1` and `g = 3 + ⌈4/δ⌉`. With probability at least `1 - 2/n` the following holds for all agreement sets `A ⊂ [n]` with at least `g` elements: for every piece, the product of the frequencies of its two regions is at least `n^(-1-δ)`.*

*Proof.* The two regions are determined by at most three labels in `[n]`, so there are at most `n^3 + n^2` pairs of regions. Given the frequencies, the other labels lie in both regions independently with probability `p`, the product. If `p < n^(-1-δ)`, then at least `g-3` of them do so with probability at most `(np)^(g-3) ≤ n^(-δ(g-3)) ≤ n^(-4)`. A piece has at least `g` labels in both regions. QED

This is the main point. A single label may well sit in a pair of regions that is much too small for it, and for the best `A` one cannot exclude that most labels do. A batch of `O(1/δ)` labels cannot, because there are only polynomially many pairs of regions.

**Lemma 5 (a region contains a large block).** *Let `0 < δ < 1`. For large `n`, with probability at least `1 - 1/n`: every region `R = R(a;c,d)` with `a,c,d ≤ n` and `|R| ≥ n^(-2)` contains a block `F(k|c)` with `k ≤ n^4` and `|F(k|c)| ≥ n^(-δ)|R|`.*

*Proof.* Follow the block of `c`; `M_t = exp(-ξ_t)`. `R` is the disjoint union of the blocks that split off in the time interval `[s,u)`, where `s` and `u` are the times when `a` and `d` leave. So `|R| = M_(s-) - M_(u-) = M_(s-)(1 - e^(-D))` with `D = ξ_(u-) - ξ_(s-)`. Put `D' = min(D, log 2)`, and let `u'` be the first time when `ξ - ξ_(s-)` reaches `D'` (or `u' = u`). Suppose all blocks that split off in `[s,u)` have frequency below `n^(-δ)|R|`. Up to `u'` the frequency before a jump is at least `M_(s-)/2`. So the jumps `Δ` of `ξ` satisfy `1 - e^(-Δ) ≤ 2n^(-δ)(1-e^(-D)) ≤ 4n^(-δ)D'`, hence `Δ ≤ z := 8n^(-δ)D'` for large `n`. Their sum is at least `D' = n^δ z/8`. Take a power of 2, `z'`, in `[z,2z]`. Then in `[s,u']` there is no jump larger than `z'` and the sum of the jumps is at least `n^δ z'/16`. Since `D' ≥ |R|/2`, there are only `O(log n)` values for `z'`, and `z' ≥ n^(-3)`. Since `M_(s-) ≥ n^(-2)`, there are at most `2 log n / z' ≤ n^4` larger jumps before `s`. By Lemma 1 the event has probability at most `n · O(log n) · 2n^4 · 2exp(-c n^δ/16)`.

For the condition `k ≤ n^4`: for each `c ≤ n` at most `n^(2+δ)` blocks of frequency at least `n^(-2-δ)` split off from the block of `c`. Given these blocks, the other labels are independent. So one of them is missed by all labels in `(n,n^4]` with probability at most `n^(2+δ) exp(-n^(2-δ)/2)`. QED

## 2. The lower tail

**Lemma 6.** *There are `c', η_0 > 0` such that for `η ≤ η_0` and `h ≥ 1`, with probability at least `1 - 2^(h+1) e^(-c'/η)`, one finds in `T` `2^h` disjoint blocks of frequency at least `η^h` that are fresh and independent given their frequencies.*

*Proof.* Let `h = 1`. Follow the larger child, until its frequency is below `1/2` for the first time. At this moment it is at least `1/4`. If no block of frequency at least `η` splits off until then (included), then all jumps of `ξ^h` are at most `z = 4η`, but their sum is at least `log 2`. By Lemma 1 this has probability at most `2e^(-c'/η)`. Otherwise stop when the first such block splits off. Both children have frequency at least `min(η,1/4)`, and they are fresh. For `h > 1` repeat this in each block. QED

**Lemma 7.** *For all `δ > 0` and `κ ≥ 1` there is `n_1` such that for all `n ≥ n_1` and all `m ≥ 1`: `P(C_m < n^(-δ) q(m)) ≤ n^(-κ)`.*

*Proof.* If `m ≤ n^δ`, then `n^(-δ)q(m) ≤ 1 ≤ C_m`. Let `m > n^δ`, `h = ⌈log_2(8(κ+1) log n)⌉`, and `η = n^(-δ/(8h))`. Apply Lemma 6 to both trees. Since `h` is of order `log log n`, `1/η` is larger than every power of `log n`, and the error is at most `n^(-κ-1)`. We get `2^h` pairs of blocks `(D^1_j, D^2_j)` with products at least `n^(-δ/4)`. With probability at least `1 - 2^h exp(-n^(3δ/4)/8)` each `D^1_j ∩ D^2_j` has at least `m' = ⌈m n^(-δ/4)/2⌉` elements in `[m]`. By (Fresh), `C_m` is then at least the maximum of `2^h` independent copies of `C_(m')`.

*Thinning.* `P(C_(m') ≥ q(m)m'/(8m)) ≥ 1/8`. Indeed `C_(m')` has the law of the largest agreement set in a uniform random `S ⊂ [m]` with `m'` elements. Let `A ⊂ [m]` be a largest one in `[m]`; with probability at least `1/4`, `|A| ≥ q(m)`. The mean of `|A∩S|` is `|A|m'/m =: μ` and the variance is at most `μ`. If `μ ≥ 8`, then `|A∩S| ≥ μ/2` with probability at least `1/2`. If `μ < 8`, then `q(m)m'/(8m) ≤ 1`.

All copies are smaller with probability at most `(7/8)^(2^h) ≤ n^(-κ-1)`. And `q(m)m'/(8m) ≥ q(m) n^(-δ/4)/16 ≥ n^(-δ)q(m)`. QED

## 3. The exponent exists

**Proposition 8.** *Let `0 < δ < 1/10` and `g = 3 + ⌈4/δ⌉`. For `n ≥ n_0(δ)` and all `m ≥ 1`, with `N = ⌈2n^(1+5δ) m⌉`:* `q(N) ≥ n^(-2δ) q(n) q(m) / (4g)`.

*Proof.* If `n^(-δ)q(n) < g`, the claim follows from `q(N) ≥ q(m)`. Otherwise let `A ⊂ [n]` be a largest agreement set. With probability near 1 we have:

1. `|A| ≥ n^(-δ) q(n)` (Lemma 7), so there are at least `n^(-δ)q(n)/(4g)` pieces.
2. All pairs of regions have products at least `n^(-1-δ)` (Lemma 4).
3. Each region contains a block `F_i(x|y)` with `x,y ≤ n^4` and at least `n^(-δ)` times its frequency. For segments this is Lemma 5. For `cl_i(a∧b)` take the larger one of `F_i(a|b)` and `F_i(b|a)`. So each piece `j` has a pair of blocks `(E^1_j,E^2_j)` with product at least `n^(-1-3δ)`.
4. For *all* pairs `(F_1(x|y), F_2(x'|y'))` with `x,y,x',y' ≤ n^4` and product at least `n^(-1-3δ)`: their intersection `J` has at least `m` elements in `[N]`, and the first `m` elements of `J` contain an agreement set with at least `n^(-δ)q(m)` elements. Indeed there are at most `n^16` pairs. The first part fails for one of them with probability at most `exp(-n^(2δ)/8)`. By (Fresh), the largest agreement set in the first `m` elements of `J` has the law of `C_m`, so by Lemma 7 with `κ = 17` the second part fails with probability at most `n^(-17)`.

In 4 all pairs are treated at once, so it does not matter that the choice of the pairs in 3 depends on the trees and the labels. By Lemma 3 the agreement sets in the pairs `(E^1_j,E^2_j)` together form an agreement set in `[N]`. So `C_N ≥ n^(-δ)q(n)/(4g) · n^(-δ)q(m)` with probability at least `1/4`. QED

**Theorem A, first part.** *`log q(n)/log n` converges to a number `γ ≤ 1/2`, and `log C_n/log n -> γ` in probability.*

*Proof.* Let `γ' = limsup log q(n)/log n`. Fix `δ` and `n ≥ n_0(δ)`. Start with `m_0 = 1` and `m_(k+1) = ⌈2n^(1+5δ)m_k⌉ ≤ 3n^(1+5δ)m_k`. Then `q(m_k) ≥ (n^(-2δ)q(n)/(4g))^k` and `m_k ≤ (3n^(1+5δ))^k`. Since `q` is nondecreasing,

`liminf_(M->∞) log q(M)/log M ≥ [log q(n) - 2δ log n - log(4g)] / [(1+5δ) log n + log 3]`.

Let `n -> ∞` along a sequence that realises `γ'`: the liminf is at least `(γ'-2δ)/(1+5δ)`. Let `δ -> 0`. So the limit `γ` exists, and `γ ≤ 1/2` by Lemma 2. The lower bound for `C_n` is Lemma 7 with `m = n`; the upper bound is part of the next lemma. QED

**Lemma 9 (upper tail).** *For every `x ∈ (0,1]`: `P(C_n ≥ n^(γ+x)) ≤ n^(-x+o(1))`.*

*Proof.* Suppose the probability is at least `n^(-r)` for infinitely many `n`, with `r < x`. Let `ε > 0` be small and `s = n^(-r-2ε)`. Freeze every block when its frequency is below `s` for the first time. For the block of a tagged label the frequency is then at least `s^(1+ε)`, except with a probability that tends to 0 (`ξ` has finite mean, so the jump over the level `log(1/s)` is `o(log(1/s))`). So with probability at least `3/4` there are at least `1/(2s) ≥ n^(r+ε)` frozen blocks of frequency at least `s^(1+ε)`. They are fresh. Do this in both trees and pair `⌈n^(r+ε)⌉` blocks. The products are at least `s^(2+2ε)`. With `N = ⌈2n s^(-2-2ε)⌉` each pair has in the mean at least `2n` common labels in `[N]`, so it has fewer than `n` with probability at most `e^(-n/4)`. There are at most `n^2` pairs, so with probability tending to 1 all of them have at least `n` common labels in `[N]`. (The numbers of labels in different pairs are not independent, but this is not needed.) Given the blocks, the largest agreement sets in the first `n` common labels of the different pairs are independent, and each has at least `n^(γ+x)` elements with probability at least `n^(-r)`. So `C_N ≥ n^(γ+x)` with probability at least `(9/16)(1 - (1 - n^(-r))^(n^(r+ε))) - n^2 e^(-n/4) ≥ 1/4`, that is, `q(N) ≥ n^(γ+x)`. Since `N = n^(1+2r+O(ε))`, this gives `(1+2r)γ + O(ε) ≥ γ + x`, so `x ≤ 2γr + O(ε) ≤ r + O(ε)`. For small `ε` this is a contradiction. QED

**Theorem A, second part.** *`E C_n = n^(γ+o(1))`, and almost surely `log C_n/log n -> γ` when `n` grows and `T_1, T_2` are fixed.*

*Proof.* `E C_n ≥ q(n)/4`. For the upper bound cut `[0,1]` into steps of length `ε`. By Lemma 9, `E[C_n; n^(γ+x) ≤ C_n < n^(γ+x+ε)] ≤ n^(γ+x+ε) n^(-x+o(1))` for every `x` in the grid. So `E C_n ≤ n^(γ+2ε)` for large `n`. For the last claim use Lemma 7, Lemma 9 and Borel–Cantelli along the powers of 2, and that `C_n` is nondecreasing. QED

## 4. The exponent in terms of the limit trees

A *matching* is a finite or countable family of pairs `(E^1_j, E^2_j)`, where the `E^i_j = F_i(·|·)` are disjoint blocks of `T_i`, such that one label chosen in each `E^1_j ∩ E^2_j` always gives an agreement set (for an infinite family: every finite part of it is one). By Cauchy–Schwarz `Σ_j (|E^1_j||E^2_j|)^(1/2) ≤ 1`.

**Theorem B.** *Let `s ≥ 0`, and let `V_s(ε)` be the supremum of `Σ_j (|E^1_j||E^2_j|)^s` over all matchings with all products at most `ε`. Almost surely: if `s < γ`, then `V_s(ε) = ∞` for every `ε > 0`; if `s > γ`, then `V_s(ε) -> 0` for `ε -> 0`.*

*Proof.* Let `s < γ`. By 1–3 in the proof of Proposition 8 there is almost surely, for a sequence of `n`, a matching with at least `n^(γ-2δ)` pairs, all with products at least `n^(-1-3δ)`. At most `ε^(-1/2)` of the products are larger than `ε`. The other pairs give a sum of at least `n^(γ-3δ-(1+3δ)s)`, and for small `δ` this tends to infinity.

Let `s > γ`, and suppose that `V_s(ε) ≥ 2ζ > 0` for all `ε`. For each `ε` there is a finite matching with products at most `ε` and sum at least `ζ`. So for some `l` with `2^(-l) ≤ 2ε` at least `cζ 2^(ls)/l^2` of the products are in `(2^(-l-1), 2^(-l)]`. The matching depends only on the trees. The trees as measured trees and the labels are independent: given the trees, the labels are independent random leaves. With `n = l 2^(l+1)` each of these pairs has a common label in `[n]` with probability at least `1 - e^(-l)`. So `C_n ≥ cζ 2^(ls)/(2l^2)` with probability at least `1 - 2e^(-l)`, for arbitrarily large `l`. This contradicts `log C_n/log n -> γ < s`. QED

## 5. Strictly below 1/2

Now let `ν` be finite and without atoms, for example `ν(ds) = ds` (the coalescent). We may assume that `ν` is a probability measure. Then `T` is a binary tree with nodes `v ∈ V = ∪_k {1,2}^k`, blocks `D_v`, and independent shares `U_v`, `1-U_v` of the children, where the law of `U` is symmetric and has no atoms. So `κ(η) = sup_p P(|U-p| ≤ η) -> 0` for `η -> 0`. Write `B_u` for the blocks of `T_1` and `D_v` for those of `T_2`.

Fix a matching. For `u ∈ V` let `Φ_u` be the set of its pairs with `E^1_j ⊂ B_u`. If `Φ_u ≠ ∅` let `φ(u)` be the deepest node of `T_2` with `D_φ(u) ⊃ E^2_j` for all `j ∈ Φ_u`. If both children of `u` have `Φ ≠ ∅`, then `φ(u1)` and `φ(u2)` lie above *different* children of `φ(u)`. (They do not both lie above the same child, since `φ(u)` is the deepest node. In all other cases some triple would be split differently in the two trees: if `j,k ∈ Φ_(u1)` lie on different sides of `φ(u)` and `j' ∈ Φ_(u2)` is on the side of `j`, then `T_1` has `jk|j'` and `T_2` has `jj'|k`; the other case is the same with `1` and `2` exchanged.) So the `D_φ(u)`, `u ∈ {1,2}^h` with `Φ_u ≠ ∅`, are disjoint. Put

`p = |B_(u1)|/|B_u|`, `q_i = |D_φ(ui)|/|D_φ(u)|` (or `0` if `Φ_(ui) = ∅`), `Z_u = √(p q_1) + √((1-p) q_2)`.

Since `q_1 + q_2 ≤ 1`,

`1 - Z_u = (1/2)[(√p - √q_1)² + (√(1-p) - √q_2)² + (1-q_1-q_2)] ≥ (1/8) max((p-q_1)², (1-p-q_2)²)`.   (1)

Let `0 < η < α/2`. Call `u` *good* if `α ≤ p ≤ 1-α`, and *matched* if `|p-q_1| ≤ η` and `|1-p-q_2| ≤ η`. If `u` is good and matched, then `q_1,q_2 > 0`. Then the children of `φ(u)` have shares at least `q_1` and `q_2`, so `U_φ(u)` is within `η` of `p` or `1-p`, and `φ(u1), φ(u2)` are strictly above `φ(u)`.

**Lemma 10.** *One can choose `α`, then `η`, such that for large `h`, with probability at least `1 - e^(-h)`, for all matchings and all `u ∈ {1,2}^h` with `Φ_u ≠ ∅` and `|D_φ(u)| ≥ e^(-3h)`: fewer than `h/2` of the ancestors of `u` are good and matched.*

*Proof.* Fix `T_1`, `u`, and the first `ℓ = ⌈h/2⌉` good and matched levels `i_1 < ... < i_ℓ`; there are at most `2^h · 2^h` choices for `u` and the levels. If the claim fails, there is a strict chain `v_1, ..., v_ℓ` of nodes of `T_2` with `|D_(v_ℓ)| ≥ e^(-3h)` such that `U_(v_k)` is within `η` of `p_k` or `1-p_k`, where the `p_k` are given numbers. The expected number of such chains is at most `e^(6h) S_ℓ`, where `S_ℓ` is the expectation of `Σ |D_(v_ℓ)|²` over all chains with this property and without the condition on `|D_(v_ℓ)|`. Let `K_2 = E Σ_v |D_v|² = 1/(2E[U(1-U)]) < ∞`. Given `v_1`, the share `U_(v_1)` is independent of `|D_(v_1)|` and of the trees above its children, and the squares of the children's shares add up to at most 1. So `S_ℓ ≤ K_2 · 2κ(η) · S_(ℓ-1)`, and `S_ℓ ≤ (2K_2 κ(η))^ℓ`. In total the probability is at most `4^h e^(6h) (2K_2κ(η))^(h/2)`. This is at most `e^(-h)` if `η` is small. QED

**Proposition 11.** *There are `ρ ∈ (0,1]` and `h_0` such that for `h ≥ h_0`, with probability at least `1 - 2e^(-h)`, for all matchings* `Σ_(u ∈ {1,2}^h, Φ_u ≠ ∅) (|B_u||D_φ(u)|)^(1/2) ≤ 3e^(-ρh)`.

*Proof.* We split the sum into three parts.

*(i) `u` has fewer than `3h/4` good ancestors.* For a tagged label the levels are good independently, each with a probability that tends to 1 for `α -> 0`. So for small `α` the expected frequency of the union of these `B_u` is at most `e^(-4h)`, and with probability at least `1 - e^(-2h)` the frequency is at most `e^(-2h)`. By Cauchy–Schwarz this part is at most `e^(-h)`.

*(ii) `|D_φ(u)| < e^(-3h)`.* This part is at most `e^(-3h/2) Σ_u |B_u|^(1/2) ≤ e^(-3h/2) 2^(h/2) ≤ e^(-h)`.

*(iii) All other `u`.* By Lemma 10 at least `3h/4 - h/2 = h/4` ancestors of `u` are good and not matched, and for them `Z ≤ 1 - η²/8` by (1). Go from the root to level `h` at random, from `u` to `u1` with probability `√(p q_1)/Z_u` and to `u2` with probability `√((1-p) q_2)/Z_u`. The probability to arrive at `u` is `(|B_u||D_φ(u)|/|D_φ(∅)|)^(1/2) / Π Z`, with the product over the ancestors of `u`. So this part is at most the expectation of `Π Z` over the paths that end in (iii), and hence at most `(1-η²/8)^(h/4)`. QED

**Theorem C.** *If `ν` is finite and has no atoms, then `γ < 1/2`.*

*Proof.* If `γ ≤ 1/5` there is nothing to prove. Otherwise let `h = ⌊(log n)/4⌋`, and let `δ > 0` be small. As in Theorem B there is, with probability near 1, a matching with at least `n^(γ-2δ)` pairs and products at least `n^(-1-3δ)`. At most `2^(h+1) ≤ n^(1/5)` of the blocks `E^1_j` are not contained in some `B_u`, `u ∈ {1,2}^h`. For the others, by Cauchy–Schwarz in each `B_u` and Proposition 11, `Σ (|E^1_j||E^2_j|)^(1/2) ≤ 3e^(-ρh) ≤ 9n^(-ρ/4)`. So

`n^(γ-2δ) ≤ n^(1/5) + 9 n^(1/2 + 3δ/2 - ρ/4)`,

and with `δ -> 0`: `γ ≤ max(1/5, 1/2 - ρ/4) < 1/2`. QED

## 6. Remarks

* **Several trees.** For `k` independent trees the same proof works with products of `k` frequencies. The exponent exists and is at most `1/k`.
* **Two different laws.** Sections 1 to 4 never use that `T_1` and `T_2` have the same law. So for every pair `ν_1, ν_2` with (E) and (J), for example one uniform and one coalescent tree, there is an exponent `γ(ν_1,ν_2) ≤ 1/2` with the properties in Theorems A and B. Section 5 uses that both measures are finite, but the absence of atoms only for `T_2`.
* **Atoms.** Without the condition in Theorem C the claim can fail. If `U` is always `1/2`, or always `1/3` or `2/3`, both trees have the same shape and `γ = 1/2`; see Misra and Sullivant (2019) for equal shapes.
* **Where the ideas come from.** Section 5 follows the proof of Budzinski and Sénizergues (arXiv:2304.00905v2) for uniform trees. Inequality (1) is the computation in their Lemma 17. Proposition 11 is the counterpart of their Corollary 18. Good scales, and mismatches at half of them, are their Definition 10, Lemma 11 and Proposition 13. The last step, few regions and Cauchy–Schwarz in each, is the frame of their Section 4.2. Two things are different here. They count candidate sequences for the images of branch points with a deterministic lemma (Lemma 14); we count chains with the weight `|D|²`. They use the mass measure on paths and a martingale; we use the measure proportional to `√(pq)`, and the identity in (iii) replaces the martingale.

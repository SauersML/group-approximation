---
rg: 2
id: op-hadwiger-zero-one-skeleton-gap-proof
kind: route
title: Two coordinates chosen from the sign vector go to the top; a facet is good as soon as it contains both
target: op-hadwiger-zero-one-skeleton-gap
requires: [op-zero-one-bodies-scheme-lemma, op-hadwiger-zero-one-largest-facet, op-illumination-equals-covering]
---
We use `V = {1,...,d}`, `Δ`, facets, good orders and schemes as in [[op-zero-one-bodies-scheme-lemma]]. `P_m ⊆ K ⊆ P_n` means that all subsets of `V` with `m` elements are in `Δ` and none with `n+1` elements. So every facet `F` has `m <= |F| <= n`. If `V in Δ`, then `K = [-1,1]^d` and `I(K) = 2^d`. So let `V not in Δ`.

**(1)** *Let `F` be a facet and `q = |F| - m + 1`. If the `q` highest elements of an order `π` are in `F`, then `F` is good for `π`.* Let `j not in F`. The `q` highest elements are in `F` and above `j`. So the set `{i in F : i below j} ∪ {j}` has at most `|F| - q + 1 = m` elements and is in `Δ`.

## A function on sign vectors

Let `A = {0,1,...,a-1}`, `a >= 3`, with addition modulo `a`. For `z in {0,1}^A` that is not constant let `Z = {i : z_i = 0}`, a nonempty proper subset, and define `α(z) in A`:

* `α(z) = y+1` if `Z = {y}`;
* `α(z) = y` if `Z = {y,y+1}` (as `a >= 3`, there is only one such `y`);
* `α(z)` is any element of `Z` in all other cases.

**(2)** *Let `X` be a nonempty proper subset of `A`, and let the values of `z` on `A\X` be prescribed. Then the values on `X` can be chosen such that `z` is not constant and `α(z) not in X`.*

*Proof.* Let `Z_0` be the set of prescribed zeros, `Z_0 ⊆ A\X`. If `Z_0 = ∅`, there is `x in X` with `x+1 not in X`. Choose `Z = {x}`; then `α(z) = x+1`. If `Z_0 = {y}` and `y+1 not in X`, choose `Z = {y}`; then `α(z) = y+1`. If `Z_0 = {y}` and `y+1 in X`, choose `Z = {y,y+1}`; then `α(z) = y`. If `Z_0` has at least two elements, choose `Z = Z_0`; then `α(z) in Z_0`. In each case `Z` is not empty and not `A`. ∎

For any set `A` with at least three elements, `α_A` denotes such a function for some cyclic order of `A`.

## The pair lemma

**(3)** *Let `n >= 4` and `d = |V| >= n`, or let `n = 3` and `d = 6`. There are functions `t_1, t_2 : {0,1}^V -> V`, `t_1(s) != t_2(s)` for all `s`, such that*

* (P1) *for `F ⊆ V` with `|F| = n` and `σ in {0,1}^F` there is `s` with `s = σ` on `F` and `t_1(s), t_2(s) in F`;*
* (P2) *for `F ⊆ V` with `|F| = n-1` and `σ in {0,1}^F` there is `s` with `s = σ` on `F` and `t_1(s) in F`.*

*Proof.* Induction on `d`. Put `D = V\F`; the values of `s` on `D` are free.

*Case `d <= 2n-2`.* Let `L = d-n+1`, so `2L <= d`. Choose distinct elements `a_0,...,a_{L-1}, b_0,...,b_{L-1}` of `V`. Let `h` be the number of ones of `s` modulo `2L`. If `h < L`, let `(t_1,t_2) = (a_h,b_h)`; otherwise let `(t_1,t_2) = (b_{h-L},a_{h-L})`. (P1): `D` has `L-1` elements, so the number of ones takes `L` consecutive values, and `{t_1,t_2}` takes all `L` values `{a_i,b_i}`. These sets are disjoint, so one does not meet `D`. (P2): `D` has `L` elements, so the number of ones takes `L+1 <= 2L` consecutive values, and `t_1` takes `L+1` different values. One is not in `D`.

In the other two cases `V` is the disjoint union of sets `A` and `B` with at least three elements. We write `s = (s_A,s_B)`. "Constant" means that all entries are equal. If neither `s_A` nor `s_B` is constant, let `(t_1,t_2) = (α_A(s_A),α_B(s_B))`.

*Case `d = 2n-1`* (then `n >= 4`). Let `|A| = n-1` and `|B| = n`. The remaining rules are:

* `s_A = 0` and `s_B` not constant: `t_1 = α_B(s_B)`, `t_2` another element of `B`;
* `s_A = 1` and `s_B` not constant, or both constant: `t_1,t_2 in A`;
* `s_A` not constant and `s_B` constant: `t_1,t_2 in B`.

(P1), `|F| = n`:

* `F` meets `A` and `B`, and `A ⊄ F`. Then `D ∩ A` and `D ∩ B` are nonempty proper subsets of `A` and `B`. By (2) we can choose `s_A,s_B` not constant with `α_A(s_A), α_B(s_B) not in D`.
* `F = A ∪ {b}`, `b in B`. If `σ` is not constant on `A`, choose `s_B` by (2) with `X = B\{b}`; then `α_B(s_B) = b`. If `σ = 1` on `A`, choose `s_B` not constant; then `t_1,t_2 in A`. If `σ = 0` on `A`, choose `s_B` constant; then `t_1,t_2 in A`.
* `F = B`. If `σ` is constant, choose `s_A` not constant. If not, choose `s_A = 0`. Then `t_1,t_2 in B`.

(P2), `|F| = n-1`:

* `F = A`. If `σ` is not constant, choose `s_B` not constant, so that `t_1 = α_A(σ)`. If `σ` is constant, choose `s_B` constant.
* `F` meets `A`, `F != A`. By (2) choose `s_A` not constant with `α_A(s_A) in F`. At least two elements of `B` are in `D`, so `s_B` can be chosen not constant. Then `t_1 in F`.
* `F ⊆ B`, `F = B\{b}`. Choose `s_A = 0`, and `s_B` by (2) with `X = {b}`. Then `t_1 = α_B(s_B) != b`.

*Case `d >= 2n`.* Let `|A| = n` and `|B| = d-n >= n`. By induction there are functions `t_1', t_2'` for `B` and the same `n`. (For `n = 3`, `d = 6` we have `|B| = 3 <= 2n-2`, which is the first case.) The remaining rules are:

* `s_A` not constant and `s_B` constant, or both constant with the same value: `t_1,t_2 in A`;
* `s_A` constant in all other cases: `t_i = t_i'(s_B)`.

(P1), `|F| = n`. If `F` meets `A` and `B`, then `D ∩ A` and `D ∩ B` are nonempty proper subsets, and we use (2) twice. If `F = A`, choose `s_B` constant, with the value of `σ` if `σ` is constant. If `F ⊆ B`, choose `s_B` by induction with `t_1'(s_B), t_2'(s_B) in F`, and `s_A` constant, with the other value if `s_B` is constant.

(P2), `|F| = n-1`. If `F` meets `A`, then `D ∩ A` is a nonempty proper subset of `A`. Choose `s_A` by (2) with `α_A(s_A) in F`, and `s_B` not constant; this is possible as at least two elements of `B` are in `D`. If `F ⊆ B`, choose `s_B` by induction with `t_1'(s_B) in F`, and `s_A` as before. ∎

## Part 1

Here `m = n-1`. If `n <= 3`, all facets have at most three elements, and this is case 2 of [[op-hadwiger-zero-one-largest-facet]]. Let `n >= 4`. To `s in {0,1}^V` attach an order with highest element `t_1(s)` and second highest `t_2(s)`. A facet with `n` elements is good if it contains both, and a facet with `n-1` elements is good if it contains `t_1(s)`, by (1). So by (3) these `2^d` pairs form a scheme, and `I(K) <= 2^d` by part 1 of the scheme lemma. ∎

## Part 2

Let `k = n-m+1 <= √d/3` and `r = d-n`. If `k = 1`, then `P_{n-1} ⊆ P_n = K` (for `n = 1` all facets have one element), and part 1 or case 2 of [[op-hadwiger-zero-one-largest-facet]] applies. So let `k >= 2`; then `d >= 36`.

*Case (a): `k(r+k) <= d`.* As `r+k = d-m+1`, there are `L = d-m+1` pairwise disjoint sets `T_0,...,T_{L-1}` with `k` elements in `V`. To `s` attach an order in which the elements of `T_i` are the highest, `i` the number of ones of `s` modulo `L`. Let `F` be a facet with prescribed values. As `|V\F| = d-|F| <= L-1`, the number `i` takes at least `d-|F|+1` different values. `V\F` meets at most `d-|F|` of the sets `T_i`. So `T_i ⊆ F` for one of these values, and `F` is good by (1), because `|F|-m+1 <= k`. So we have a scheme of length `2^d`.

*Case (b): `n <= d/5`.* It is enough to illuminate the extreme points, and one direction for each of them suffices. Their number is at most `Σ_{|F| <= n} 2^{|F|} <= 2^n · 2^{H(1/5)d}`, by the standard bound `Σ_{i <= d/5} C(d,i) <= 2^{H(1/5)d}`, where `H(x) = -x log_2 x - (1-x) log_2(1-x)`. As `H(1/5) + 1/5 < 0.93`, it is less than `2^d`.

*Case (c): neither.* Then `r > d/k - k >= 3√d - √d/3 = (8/3)√d`. Also `m = n-k+1 > d/5 - √d/3 + 1`, so `m/d > 1/5 - (√d/3-1)/d >= 1/5 - 1/36 > 1/6`, because `(x/3-1)/x^2` has its maximum for `x > 0` at `x = 6`. Choose for each `s in {0,1}^V` an order uniformly at random, independently. Let `F` be a facet and `q = |F|-m+1 <= k`. The `q` highest elements are in `F` with probability `Π_{i=0}^{q-1} (|F|-i)/(d-i) >= (m/d)^q >= 6^{-k}`. So for `σ in {0,1}^F` the probability that `F` is not good for the order of any `s` with `s = σ` on `F` is at most `(1-6^{-k})^{2^{d-|F|}} <= exp(-6^{-k}2^r)`. There are fewer than `3^d` pairs `(F,σ)`. So a scheme of length `2^d` exists if `6^{-k}2^r >= d ln 3`. And `r - k log_2 6 >= (8/3 - 0.87)√d > 1.79√d >= log_2(d ln 3)` for `d >= 36`: at `d = 36` the two sides are `10.7...` and `5.3...`, and the left side grows faster. ∎

**A check by program.** `research/artifacts/op-convex/matroid_check.py` tests (P1) and (P2) for the functions of (3), for all `4 <= n <= d <= 10`. No failure was found. This is a test of the text, not part of the proof.

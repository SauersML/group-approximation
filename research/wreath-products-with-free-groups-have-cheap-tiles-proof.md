---
rg: 2
id: wreath-products-with-free-groups-have-cheap-tiles-proof
kind: route
title: Choose a window of places in L such that shifted windows still meet, and long elements in general position at all places of the window
target: wreath-products-with-free-groups-have-cheap-tiles
requires:
  - tile-cost-counts-the-factors
  - groups-with-hyperbolic-quotients-have-cheap-tiles
---

This is the proof of part 1 of `tile-cost-counts-the-factors`, with places of `L` instead of factors. The new point is the window in Step 1.

## Step 0. Notation

Let `G = H ≀ L` with `H ∈ 𝓗`. An element of `G` is a pair `x = (φ, λ)` with `λ ∈ L` and a function `φ: L → H` that is 1 at almost all places, and

    (φ, λ)(ψ, μ) = (s ↦ φ(s)ψ(λ⁻¹s), λμ).

Write `λ(x) = λ` and `x_s = φ(s)` for `s ∈ L`. For `p ∈ L` let

    x[p] = x_{λ(x)p},

what `x` sees at the position `p` from its own place. From the multiplication rule, for `x, t ∈ G` and `z ∈ N`,

(1) `(xz)[p] = x[p]z_p`, and `(xt)[p] = x[kp]t_{kp}` with `k = λ(t)`.

Let `d`, `|·|`, `(·|·)` and `δ` be as in Step 1 of the proof of `tile-cost-counts-the-factors`, for the group `H`. We use from there

(2) `(x|y) ≥ min((x|u), (u|y)) − δ`; `(bx|by)` differs from `(x|y)` by at most `|b|`; and for `g = xz⁻¹` in `H`: `(x⁻¹|z⁻¹) + (g⁻¹|z) = |z|`, `|g| = |x| + |z| − 2(x⁻¹|z⁻¹)`, `|x| = |g| + |z| − 2(g⁻¹|z)`.

For `x ∈ G` let `‖x‖ = Σ_{s ∈ L} |x_s|`, a finite sum. By the multiplication rule `‖xt‖ ≥ ‖x‖ − ‖t‖`.

## Step 1. The window

Let `F ⊂ G` be finite and nonempty. As in the cited proof we may assume `1 ∈ F`. Put `𝓑 = FF⁻¹ ⊇ F`. A finite set `P ⊆ L` is a *window for* `F` if `1 ∈ P` and

- (W1) for every `b ≠ 1` in `𝓑` with `λ(b) = 1` there is `p ∈ P` with `b_p ≠ 1`;
- (W2) for every `b ∈ 𝓑` with `k = λ(b) ≠ 1` there is `p ∈ P` with `kp ∈ P`.

**Lemma 1.** *`F` has a window with at most `|F|` elements. If `L` is finite, then `P = L` is a window.*

*Proof.* The second part is clear. For the first part let `P_1 = λ(F)`, a set with `c` elements that contains 1. If `b = ff'⁻¹` with `f, f' ∈ F` and `k = λ(b) = λ(f)λ(f')⁻¹`, then `p = λ(f')` and `kp = λ(f)` lie in `P_1`. So (W2) holds for every set that contains `P_1`. For (W1) let `λ(f) = λ(f')`. Then `(ff'⁻¹)_s = f_sf'_s⁻¹` for all `s`. So we need places that separate the elements of each class `F_λ = {f ∈ F : λ(f) = λ}`. As different elements of a class differ at some place, `|F_λ| − 1` places are enough for this class: choose them one after the other, each one separating two elements that were not separated before. Together these are at most `c + Σ_λ (|F_λ| − 1) = |F|` places. ∎

## Step 2. The tile

**Proposition.** *Let `P` be a window for `F` with `n` elements. Then there are `z_1, …, z_n ∈ N` such that `T = F ∪ {z_1, …, z_n}` is a tile with `|F| + n` elements.*

*Choice of the `z_i`.* Let `𝓑'` be the finite set of all `b_s` and `b_s⁻¹`, `b ∈ 𝓑`, `s ∈ L`, together with 1. Apply Lemma 1 of the cited proof to `H`, `𝓑'` and the number `n^2`. We get `M ≥ 1` and, for every `ℓ`, elements `z_{i,p} ∈ H`, `1 ≤ i ≤ n`, `p ∈ P`, such that for the list `Z` of the `2n^2` elements `z_{i,p}^{±1}`

- (P1) `(bz|z') ≤ M` for all `b ∈ 𝓑'` and all members `z, z'` of `Z`, except if `b = 1` and `z, z'` are the same member;
- (P2) `|b| ≤ M` for `b ∈ 𝓑'`, and `‖b‖ ≤ M` for `b ∈ 𝓑`;
- (P3) `|z_{i,p}| ≥ ℓ`.

(For the second half of (P2) enlarge `M`.) Let `M' = 3(M + δ)` and `ℓ > 20(M + δ)`. Let `z_i ∈ N` have the value `z_{i,p}` at `p ∈ P`, and 1 at all other places. By (P1) to (P3), `T` has `|F| + n` elements.

*Bad indices.* The index `i` is *bad for* `x ∈ G` *at* `p ∈ P` if `(x[p]⁻¹|z_{i,p}⁻¹) > M'`. By (2) and (P1) at most one index is bad for `x` at `p`. Call `x` *good* if some index is bad for `x` at no `p ∈ P`, and *bad* otherwise. If `x` is bad, then at every `p ∈ P` exactly one index is bad, since `|P| = n`.

**Lemma 2.** *If `x` is bad and `b ≠ 1` lies in `𝓑`, then `xb` is good.*

*Proof.* Let `k = λ(b)`. Choose `p ∈ P` by (W1) with `b_p ≠ 1` if `k = 1`, and by (W2) with `kp ∈ P` if `k ≠ 1`. By (1) `(xb)[p] = x[kp]b_{kp}`. Let `i` be the bad index for `x` at `kp`, so `(x[kp]⁻¹|z_{i,kp}⁻¹) > M'`. If `j` were bad for `xb` at `p`, then `(b_{kp}⁻¹x[kp]⁻¹|z_{j,p}⁻¹) > M'`, and so `(b_{kp}⁻¹z_{i,kp}⁻¹|z_{j,p}⁻¹) > M' − M − δ > M`. This contradicts (P1): if `k = 1`, then `b_{kp} = b_p ≠ 1`, and if `k ≠ 1`, then `z_{i,kp}⁻¹` and `z_{j,p}⁻¹` are different members of `Z`, since `kp ≠ p`. So no index is bad for `xb` at `p`, and at most `n − 1` indices are bad for `xb` somewhere. ∎

*The copy at `x`.* For good `x` choose an index `i` that is bad nowhere, and put `r(x) = z_i`, `c(x) = xz_i⁻¹`, and `e_p = z_{i,p}` for `p ∈ P`. For bad `x` put `r(x) = 1`, `c(x) = x`, and `e_p = z_{j,p}⁻¹` with the bad index `j` at `p`. In both cases `x = c(x)r(x)`. With `c = c(x)`

(3) `(c[p]⁻¹|e_p) > M'` for all `p ∈ P`;

for good `x` it is at least `ℓ − M'` by (1) and (2). If `t = z_j ≠ r(x)`, then `z_{j,p}` and `e_p` are different members of `Z`, so `(c[p]⁻¹|z_{j,p}) ≤ M + δ` by (2), (3) and (P1). So for `w = cz_j`

(4) `|w[p]| ≥ |c[p]| + ℓ − 2M − 2δ` and `(w[p]⁻¹|z_{j,p}⁻¹) ≥ ℓ − M − δ` for all `p ∈ P`.

**Lemma 3.** *Suppose that `w = c(x)t = c(x')t'` with `t, t' ∈ T`, `t ≠ r(x)`, `t' ≠ r(x')`. Then `c(x) = c(x')`.*

*Proof.* Write `c = c(x)`, `c' = c(x')`, and `e_p`, `e'_p` for the members that belong to `x` and `x'`. Suppose `c ≠ c'`.

*Both `t, t' ∈ F`.* Then `b = c'⁻¹c = t't⁻¹ ≠ 1` lies in `𝓑`, and `c = c'b`. Let `k = λ(b)` and choose `p` as in the proof of Lemma 2. Then `c[p] = c'[kp]b_{kp}`. By (3) `(b_{kp}⁻¹c'[kp]⁻¹|e_p) > M'` and `(c'[kp]⁻¹|e'_{kp}) > M'`. So `(b_{kp}e_p|e'_{kp}) > M' − M − δ > M`, which contradicts (P1) as in Lemma 2.

*One in `F`*, say `t ∈ F` and `t' = z_j`. Let `k = λ(t)`. For all `p ∈ P` with `kp ∈ P` we have `w[p] = c[kp]t_{kp}` by (1), so by (3) and (4) `(w[p]⁻¹|t_{kp}⁻¹e_{kp}) > M' − M` and `(w[p]⁻¹|z_{j,p}⁻¹) ≥ ℓ − M − δ > M'`, hence `(t_{kp}⁻¹e_{kp}|z_{j,p}⁻¹) > M' − M − δ > M`. If `k ≠ 1`, there is such a `p` by (W2), and `kp ≠ p`, so the members are different, against (P1). If `k = 1` and `x` is good, take `p = 1`; the members `e_p = z_{i,p}` and `z_{j,p}⁻¹` are different, against (P1). If `k = 1` and `x` is bad, then `t ≠ r(x) = 1`, and by (W1) there is `p ∈ P` with `t_p ≠ 1`, against (P1).

*None in `F`*, so `t = z_j` and `t' = z_{j'}`. By (4) at `p = 1` and (2), `(z_{j,1}⁻¹|z_{j',1}⁻¹) ≥ ℓ − M − 2δ > M`. So `j = j'`, and `c = wz_j⁻¹ = c'`. ∎

**Lemma 4.** *Put `h(x) = ‖x‖` for good `x` and `h(x) = ‖x‖ − M − 2` for bad `x`. If `y = c(x)t` with `t ∈ T`, `t ≠ r(x)`, then `h(y) > h(x) + 1`.*

*Proof.* Multiplication by `z_j^{±1}` from the right changes only the values at the places `λ(x)p`, `p ∈ P`. Let `x` be good and `c = xz_i⁻¹`. As `i` is bad nowhere, `|c[p]| ≥ |x[p]| + ℓ − 2M'` for all `p ∈ P` by (2). So `‖c‖ ≥ ‖x‖ + ℓ − 2M'`. If `t ∈ F`, then `‖y‖ ≥ ‖c‖ − M`, and if `t = z_j`, then `‖y‖ ≥ ‖c‖` by (4). So `h(y) ≥ ‖x‖ + ℓ − 2M' − 2M − 2 > ‖x‖ + 1`. Let `x` be bad, so `c = x`. If `t ∈ F`, then `t ≠ 1`, so `y` is good by Lemma 2, and `h(y) = ‖y‖ ≥ ‖x‖ − M = h(x) + 2`. If `t = z_j`, then `h(y) ≥ ‖x‖ + ℓ − 3M − 2δ − 2 > h(x) + 1` by (4). ∎

*The tiling.* `h` is bounded from below. The last part of Step 2 of the cited proof, "The tiling", uses only Lemma 3 and Lemma 4. So it applies, and `T` is a tile. ∎

*Parts 1 and 2, upper bounds.* By Lemma 1 there is a window with at most `|F|` elements, so `f(m) ≤ 2m`. If `L` is finite, take `P = L`. Then every `F` lies in a tile with `|F| + |L|` elements.

## Step 3. The lower bounds

The group `N` is normal in `G`, it is the direct sum of `|L|` copies of `H`, and conjugation by elements of `G` permutes the copies. A loxodromic element of `H` has infinite order. So part 2 of `tile-cost-counts-the-factors` gives the lower bounds in parts 2 and 3.

*Part 4.* If `A` contains an infinite abelian subgroup, this is part 3 of `groups-with-hyperbolic-quotients-have-cheap-tiles`. Otherwise `A` has elements of infinite or of arbitrarily large finite order. The case `m = 1` is trivial. Let `m ≥ 2`, `n = ⌊m/2⌋`, and let `g ∈ A` have order at least `n^2` or infinite order. The proof of Lemma 3 in the proof of that page gives sets `F, E ⊆ ⟨g⟩` with `|F| ≤ m`, `|E| = n^2 ≥ m^2/9` and `E⁻¹E ⊆ F⁻¹F`. The proof of part 3 there uses only that `F` and `E` lie in one abelian subgroup of the amenable normal subgroup `A`. So every tile that contains `F` has at least `m^2/9` elements. As `f_G` is nondecreasing for infinite `G`, `f_G(m) ≥ m^2/9`. ∎

*The exception.* Let `A` be an infinite amenable group for which part 4 says nothing. Then the orders of its elements are bounded, and it has no infinite abelian subgroup. Infinite locally finite groups have infinite abelian subgroups (Hall and Kulatilaka; Kargapolov). So `A` is not locally finite, and it contains an infinite finitely generated subgroup `Q`, which is amenable and has bounded exponent. Then there is also an infinite simple group of this kind. (The rest of this paragraph was added after the review.) By the solution of the restricted Burnside problem (Zelmanov, with the reduction of Hall and Higman and the classification of finite simple groups) the orders of the finite quotients of `Q` are bounded. So `Q` has a smallest subgroup `R` of finite index. It is infinite and finitely generated, and it has no proper subgroup of finite index, since such a subgroup would have finite index in `Q`. As `R` is finitely generated, it has a maximal proper normal subgroup `R_1`. The quotient `R/R_1` is simple, infinite, finitely generated and amenable, and it has bounded exponent.

*Largest amenable normal subgroups.* For every `H = Γ/K` in `𝓗` this subgroup is trivial. Let `A'` be the preimage in `Γ` of an amenable normal subgroup `A`. If the action of `A'` were of general type, `A'` would contain two loxodromic elements that generate a free group on which every nontrivial element is loxodromic, and this free group would embed in `A`. If `A'` had unbounded orbits otherwise, it would have one or two special limit points, and `Γ` would preserve them, against general type. So `A'` has bounded orbits. As `A'` is normal, it moves all points `h^n o` by a bounded amount, for every loxodromic `h ∈ Γ`. So it fixes all points `h^±`, and `A' ⊆ K`. In `H ≀ L` this subgroup is trivial as well: the argument for `F_2 ≀ Z` in Step 5 of the proof of `tile-cost-counts-the-factors` works for every `H ∈ 𝓗` and every `L`.

## Step 4. A shorter form for free groups, by tt-gen

This section was added after the review. tt-gen found this form while writing the proof in Lean. Let `H` be a free group with `a, b` among its free generators, and `|·|` the word length. Then no Gromov products are needed. All that the proof uses about `H` is the following.

**(V)** *For every finite `B ⊂ H` and all `N, K ≥ 1` there are `z_1, …, z_N ∈ H` and subsets `V(i,+), V(i,−)` of `H`, `1 ≤ i ≤ N`, such that*

1. *`βV(e) ∩ V(e') = ∅` for all `β ∈ B` and all labels `e, e'`, except if `β = 1` and `e = e'`;*
2. *if `g ∉ V(i,−)`, then `z_ig ∈ V(i,+)` and `|z_ig| ≥ |g| + K`; if `g ∉ V(i,+)`, then `z_i⁻¹g ∈ V(i,−)` and `|z_i⁻¹g| ≥ |g| + K`.*

*Proof of (V).* Let `S` be the set of reduced words that begin with the letter `b`. Choose `2N` different integers `n(e)`, one for each label `e`, such that all `|n(e)|` and all differences `|n(e) − n(e')|`, `e ≠ e'`, are larger than the length of every element of `B`. Put `V(e) = a^{n(e)}S`. For `n = n(i,+)`, `n' = n(i,−)` and `k ≥ K + |n| + |n'|` put `z_i = a^n b a^k b⁻¹ a^{−n'}`.

For 2, let `g ∉ a^{n'}S`. Then `a^{−n'}g` does not begin with `b`. So `b a^k b⁻¹ · a^{−n'}g` is reduced as written, lies in `S`, and has length at least `2 + k + |g| − |n'|`. Hence `z_ig ∈ a^nS` and `|z_ig| ≥ |g| + K`. The statement on `z_i⁻¹ = a^{n'} b a^{−k} b⁻¹ a^{−n}` is the same.

For 1, let `β ∈ B` and `w ∈ S`. If `β = a^e`, then `a^{−n(e')}βa^{n(e)}w` is a power of `a` followed by `w`. Its exponent is not 0, unless `β = 1` and the labels are equal. If `β` is not a power of `a`, then the powers of `a` at both ends of `β` are shorter than `|n(e')|` and `|n(e)|`, so `a^{−n(e')}βa^{n(e)}w` begins with a nontrivial power of `a`. In both cases it is not in `S`. ∎

*The proof of the Proposition with (V).* Let `P` be a window for `F`, and `n = |P|`. Both (W1) and (W2) are contained in the following: for every `b ≠ 1` in `𝓑` there is `p ∈ P` with `kp ∈ P`, `k = λ(b)`, and with `kp ≠ p` or `b_{kp} ≠ 1`. Only this is used. Let `M ≥ ‖b‖` for all `b ∈ 𝓑`, and apply (V) to `B = 𝓑'` and `K = 2M + 2`, with one label pair for every `(i, p)`. Call `i` bad for `x` at `p` if `x[p]⁻¹ ∈ V((i,p),−)`. By 1 this holds for at most one `i`.

- *Lemma 2.* If `i` is bad for `x` at `kp`, then `(xb)[p]⁻¹ = b_{kp}⁻¹x[kp]⁻¹` lies in `b_{kp}⁻¹V((i,kp),−)`. By 1 this set meets no `V((j,p),−)`. So no index is bad for `xb` at `p`.
- *(3) and (4).* For every `x` and `p ∈ P` there is a label `e_p` at the place `p` with `c(x)[p]⁻¹ ∈ V(e_p)`: the label `((i,p),+)` if `x` is good and `r(x) = z_i`, by 2; and `((j,p),−)` with the bad index `j` if `x` is bad. Let `w = c(x)z_j` with `z_j ≠ r(x)`. Then `e_p ≠ ((j,p),+)`, so `c(x)[p]⁻¹ ∉ V((j,p),+)` by 1. By 2, `w[p]⁻¹ ∈ V((j,p),−)` and `|w[p]| ≥ |c(x)[p]| + K`.
- *Lemma 3.* If `c = c'b` with `b ≠ 1` in `𝓑`, then `c[p]⁻¹ = b_{kp}⁻¹c'[kp]⁻¹` lies in `V(e_p)` and in `b_{kp}⁻¹V(e'_{kp})`, against 1. If `w = ct = c'z_j` with `t ∈ F`, then `w[p]⁻¹` lies in `t_{kp}⁻¹V(e_{kp})` and in `V((j,p),−)`. For `t ≠ 1` this is against 1. For `t = 1` the element `x` is good, and `e_p = ((i,p),+)` is different from `((j,p),−)`. If `w = cz_j = c'z_{j'}`, then `j = j'` by 1.
- *Lemma 4.* Let `h(x) = ‖x‖` for good `x` and `h(x) = ‖x‖ − M − 1` for bad `x`. In the same way as before, `h(y) > h(x)`. As `h` has integer values and is bounded from below, this is enough for the tiling.

*More general actions.* Let `L` act on a set `X`, and let `N` be the direct sum of copies of `H`, one for each point of `X`, permuted by `L`. Nothing changes in the proof if places are points of `X`. So `F` lies in a tile of `N ⋊ L` with at most `|F| + |P|` elements, if `P ⊆ X` is finite and nonempty and has the property above. For `X = L` this is the Proposition. For `L = 1` and `X` with `n` points it is the upper bound for a product of `n` free groups. ∎

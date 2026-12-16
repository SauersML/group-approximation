---
rg: 2
id: first-l2-betti-numbers-of-simple-groups-are-dense-proof
kind: route
title: Keep all relations that cost much inside one residually finite subgroup B, bound the first L2-Betti number of the whole group from below by an Euler characteristic count, and make the limit simple with cheap relations of coprime order
target: first-l2-betti-numbers-of-simple-groups-are-dense
requires:
  - torsion-groups-have-every-first-l2-betti-number
---

**Conventions.** Notation, the imported facts (I1) to (I6), the class `𝒱` and Lemmas 1 to 5 are those of `torsion-groups-have-every-first-l2-betti-number-proof`. In particular `𝒱` is the class of hyperbolic, virtually special groups that are not virtually cyclic and have no nontrivial finite normal subgroup; `Z(G; E)` is the space of `ℓ²G`-valued 1-cocycles that vanish on `E`, and `dim Z(G) = 1 + β(G)` for infinite `G`.
`β_n` are the L2-Betti numbers and `β = β_1`. For a hyperbolic group `G` let `χ(G) = Σ (-1)^(dim σ)/|G_σ|`, over the orbits of cells of a contractible complex on which `G` acts cocompactly, with finite stabilizers that fix their cells pointwise. It equals `Σ (-1)^n β_n(G)`, so it does not depend on the complex. For virtually torsion-free `G` it is the rational Euler characteristic. "For long fillings" means: if the normal subgroups `N_λ` avoid a suitable finite set, as in (I1).

**Further imports.**

- (J1) *Excision* (Sun, arXiv:1809.08762, for the Cohen--Lyndon property; Petrosyan--Sun, arXiv:1908.01290, Theorem A(ii) for cohomology and one subgroup, and Remark 4.5 there for homology and families). Let `K` be hyperbolic relative to a finite family `{H_λ}`. For long fillings `K' = K/⟨⟨∪ N_λ⟩⟩`, `H'_λ = H_λ/N_λ`, one has `H_n(K, {H_λ}; A) ≅ H_n(K', {H'_λ}; A)` for all `n` and all `K'`-modules `A`, naturally in `A`. All filled subgroups belong to the family of the pair.
- (J2) *Special elements* (Osin--Thom, arXiv:1108.2411, Section 3). Let `K` be a hyperbolic group, not virtually cyclic, without nontrivial finite normal subgroup. Call `y ∈ K` *special* if it has infinite order and `E(y) = ⟨y⟩`. Every nontrivial normal subgroup of `K` contains a special element. If `y` is special and `s ∉ ⟨y⟩`, then for all large `k` the element `sy^k` has infinite order, and `⟨sy^k⟩` has index at most 2 in `E(sy^k)`. Call such elements *almost special*. (Their Lemma 3.2 says "special", and for one `k`; the proof works for all large `k`. It uses the remark that the elements of `E(sy^k)` commute with large powers of `sy^k`. They may also invert them, and then the proof gives index 2.)
- (J3) (Osin, *Elementary subgroups of relatively hyperbolic groups and bounded generation*, 2006, Lemma 4.4 and Corollary 1.7.) Let `K` be hyperbolic and hyperbolic relative to `{H_λ}`. Call an element of infinite order *loxodromic* if it is not conjugate into any `H_λ`. If `h` is loxodromic, `K` is hyperbolic relative to `{H_λ} ∪ {E(h)}`. If `s ∉ H_λ`, then `sb` is loxodromic for all but finitely many `b ∈ H_λ`; the exceptional set depends on `s`.

## Step 1. A lower bound that needs no approximation

**Definition.** A pair `(K, B)` is *admissible* if `K` is hyperbolic, not virtually cyclic, without nontrivial finite normal subgroup, and hyperbolic relative to a subgroup `B ≠ K` with `B ∈ 𝒱`, and if

(E) `H_n(B; A) = 0` and `H_n(K, B; A') = 0` for all `n ≥ 3`, all `QB`-modules `A` and all `QK`-modules `A'`.

Put `λ(K, B) = β(B) + χ(B) - χ(K)`.

**Lemma A.** `β(K) ≥ λ(K, B)`.

*Proof.* Let `𝒰` be the algebra of operators affiliated with the von Neumann algebra of `K`. The dimension of `𝒰`-modules is additive in exact sequences, `dim H_n(K; 𝒰) = β_n(K)` and `dim H_n(B; 𝒰) = β_n(B)` (Lück; for `B` one uses that `𝒰` is flat over the corresponding algebra of `B` and that induction keeps dimensions). The exact sequence of the pair and (E) give `H_n(K; 𝒰) = 0` for `n ≥ 3`, and that `H_2(B; 𝒰) -> H_2(K; 𝒰)` is injective. So `β_2(B) ≤ β_2(K)`. As `K` and `B` are infinite, `β_0 = 0`, so `χ(K) = β_2(K) - β(K)` and `χ(B) = β_2(B) - β(B)`. Hence `β(K) = β_2(K) - χ(K) ≥ β_2(B) - χ(K) = λ(K, B)`. ∎

**Lemma B (Euler characteristics).** Let `K` be hyperbolic, and hyperbolic relative to `{H_λ}`. For long fillings with hyperbolic `H'_λ`, `χ(K') - Σ χ(H'_λ) = χ(K) - Σ χ(H_λ)`.

*Proof.* The groups `H_λ` are hyperbolic, being quasiconvex in `K`, and `K'` is hyperbolic. A hyperbolic group acts cocompactly and with finite stabilizers on a contractible complex. `K` has finitely many conjugacy classes of finite subgroups, so for long fillings all finite subgroups of `K` embed into `K'`. Let `𝒰'` be the algebra of operators affiliated with the von Neumann algebra of `K'`. In the complex that computes `H_*(K; 𝒰')` a cell with stabilizer `S` contributes dimension `1/|S|`. So `Σ (-1)^n dim H_n(K; 𝒰') = χ(K)`, and in the same way for `H_λ`, `K'` and `H'_λ`. Now use the exact sequences of the pairs and (J1) for `A = 𝒰'`. ∎

**Lemma C (one relation).** Let `(K, B)` be admissible, `𝒜 ⊆ K` finite and `η > 0`.

1. Let `h ∈ K` be loxodromic relative to `{B}`. There is `c ≥ 1` such that for all large multiples `M` of `c` the group `K' = K/⟨⟨h^M⟩⟩` has these properties: `K -> K'` is injective on `𝒜` and on `B`, `h` has order `M` in `K'`, `(K', B)` is admissible, and `λ(K', B) ≥ λ(K, B) - 1/M`. If `h` is almost special, `c = 1`, since `⟨h^M⟩` is then normal in `E(h)` for every `M`.
2. Let `f ∈ B` have infinite order, and `η < β(B)`. There is `c ≥ 1` such that for all large multiples `M` of `c` the groups `B' = B/⟨⟨f^M⟩⟩_B` and `K' = K/⟨⟨f^M⟩⟩_K` have these properties: `K -> K'` is injective on `𝒜`, `f` has order `M`, `(K', B')` is admissible, `β(B') > β(B) - η`, and `λ(K', B') > λ(K, B) - η`.

*Proof of 1.* Let `E = E(h)`, a virtually cyclic group, and `c` such that `⟨h^c⟩` is normal in `E`. By (J3) `K` is hyperbolic relative to `{B, E}`. These subgroups are proper, so by (I3) there is `t` of infinite order such that `K` is hyperbolic relative to `{B, E, ⟨t⟩}`. Apply (I1) to the families `{B, E, ⟨t⟩}` and `{B, E}` with `N_E = ⟨h^M⟩` and trivial subgroups of `B` and `⟨t⟩`; for large `M` the filling is long. So `K'` contains `B`, `E' = E/⟨h^M⟩` and `⟨t⟩`.
It is hyperbolic relative to `{B, E', ⟨t⟩}` and to `{B, E'}`, and as `E'` is finite also to `{B, ⟨t⟩}` and to `{B}`. As `B` is hyperbolic, `K'` is hyperbolic. By (I2) `B ∩ ⟨t⟩` is finite, so `B ≠ K'`. `K'` is not virtually cyclic, since it contains `B`. A finite normal subgroup of `K'` is centralized by a power of `t`, so by (I2) it lies in `⟨t⟩` and is trivial.

*(E).* Let `A` be a `QK'`-module and `n ≥ 3`. In the exact sequence `H_n(K, B; A) -> H_n(K, {B, E}; A) -> H_(n-1)(E; A)` the outer terms vanish, since `E` is virtually cyclic and `n - 1 ≥ 2`. By (J1) `H_n(K', {B, E'}; A) = 0`. In the exact sequence `H_n(E'; A) -> H_n(K', B; A) -> H_n(K', {B, E'}; A)` the first term vanishes because `E'` is finite. So `H_n(K', B; A) = 0`.

*The bound.* Since `χ(E) = 0` and `χ(E') = 1/|E'|`, Lemma B gives `χ(K') = χ(K) + 1/|E'|`, and `|E'| ≥ M`.

*Proof of 2.* Let `E = E_B(f)`. By the torsion part of Step 6 of the page quoted above, applied to `B ∈ 𝒱`, there is `c` such that for all large multiples `M` of `c` the group `B'` is hyperbolic, virtually special and infinite, has no nontrivial finite normal subgroup, and contains `f` as an element of order `M`; and `B' -> B` as marked groups when `M -> ∞`. By Lemma 1(c) `β(B') > β(B) - η > 0` for large `M`, so `B' ∈ 𝒱`. Let `N` be the kernel of `B -> B'`. For large `M` it avoids any given finite set of nontrivial elements.
Choose `t` such that `K` is hyperbolic relative to `{B, ⟨t⟩}` ((I3)) and fill with `N` and the trivial subgroup of `⟨t⟩`. As in 1, `K'` is hyperbolic, not virtually cyclic, has no nontrivial finite normal subgroup, and is hyperbolic relative to `B' ≠ K'`.

*(E).* `H_n(K', B'; A) ≅ H_n(K, B; A) = 0` for `n ≥ 3` by (J1). As `B` is hyperbolic relative to `{E}`, and `H_n(B; A) = 0 = H_(n-1)(E; A)` for `n ≥ 3`, we get `H_n(B, E; A) = 0`; by (J1) `H_n(B', E'; A) = 0` with `E' = E/⟨f^M⟩` finite, and so `H_n(B'; A) = 0`.

*The bound.* By Lemma B `χ(B') - χ(K') = χ(B) - χ(K)`, so `λ(K', B') - λ(K, B) = β(B') - β(B)`. ∎

## Step 2. The start

**Proposition D.** Let `1 ≤ k ≤ d - 1`, `k - 1 ≤ x < k` and `0 < η < 1/20`. There is an admissible pair `(K, B)` such that `K` has `k + 1` generators, `x < λ(K, B) ≤ x + 2η` and `β(K) ≤ λ(K, B) + η`.

*Proof.* Let `F` be free with basis `a, z, c_1, ..., c_(k-1)`. In `F(a, z)` no two of the elements `a, z, az` have nontrivial powers that are conjugate, and none is a proper power. So `F(a, z)` is hyperbolic relative to `{⟨a⟩, ⟨z⟩, ⟨az⟩}`. The proof of Lemma 4, with `u = a`, `v = z`, `w = az`, shows for a large number `m` and `g = z^m(az)^m`: `H = ⟨a, g⟩` is free with basis `a, g`, quasiconvex, malnormal, and a proper subgroup of `F(a, z)`. The same holds in `F`, of which `F(a, z)` is a free factor. So `F` is hyperbolic relative to `{H}`.

Let `n` be an integer with `1/n < η`; so `n ≥ 20`. For a finite set `I` of positive integers let `B_I = ⟨a, g | (a^i g)^n, i ∈ I⟩` be the group of Lemma 3 with `u = a`, `N_I` the kernel of `H -> B_I`, and `K_I = F/⟨⟨N_I⟩⟩`. If `min I ≥ i_0` with `i_0` large, this filling is long, by Lemma 3.1.

*`(K_I, B_I)` is admissible if `β(B_I) > 0`.* `B_I` is hyperbolic and virtually special by Lemma 3.4, and not virtually cyclic. It acts on a contractible 2-complex, freely on vertices and edges, such that the stabilizers of the 2-cells are cyclic of order `n`, since the presentation is aspherical in the sense for relators that are proper powers (Chiswell--Collins--Huebschmann). This gives the first half of (E).
*It has no finite normal subgroup `Q ≠ 1`:* let `P ≤ Q` be of prime order `p`. By Smith theory the fixed set of `P` on the 2-complex has the mod `p` homology of a point, and it contains no point of a vertex or an open edge. So it is one point, the centre of a 2-cell. A subgroup of finite index in `B_I` normalizes `P`, since `Q` has finitely many subgroups. It fixes this point, so it is finite, and `B_I` is finite. This contradicts `β(B_I) > 0`.
The group `K_I` is hyperbolic, not virtually cyclic, without nontrivial finite normal subgroup and different from `B_I`, by the argument with `⟨t⟩` in Lemma C. Since `H_n(F, H; A) = 0` for `n ≥ 3`, (J1) gives the second half of (E).

*The lower bound.* By Lemma B `χ(B_I) - χ(K_I) = χ(H) - χ(F) = -1 + k`. So `λ(K_I, B_I) = β(B_I) + k - 1`.

*The upper bound.* Let `b ∈ Z(F; {a, g})`. Then `0 = b(g) = D b(z)`, where `D ∈ Z[F]` is the Fox derivative of `g` by `z`. Its coefficient sum is the exponent sum of `z` in `g`, which is `2m`, so `D ≠ 0`. Nonzero elements of `Z[F]` act injectively on `ℓ²F` (Linnell). So `b(z) = 0`, and `dim Z(F; {a, g}) = k - 1`. By Lemma 1(b) `dim Z(K_I; {a, g}) ≤ k - 1 + η` if `i_0` is large.
The restriction of cocycles to `B_I` has the kernel `Z(K_I; {a, g})`, and the cocycles `B_I -> ℓ²K_I` form a space of dimension `1 + β(B_I)`. So `1 + β(K_I) ≤ 1 + β(B_I) + k - 1 + η`, that is, `β(K_I) ≤ λ(K_I, B_I) + η`.

*The choice of `I`.* `β(B_∅) = 1`. By Lemma 3.5 and Lemma 1(c) we can choose `i_0 ≤ i_1 < i_2 < ...` such that for `I_j = {i_1, ..., i_j}` one has `β(B_(I_(j+1))) > β(B_(I_j)) - 2η` as long as `β(B_(I_j)) > 0`. If these values stayed positive for all `j`, the groups `B_(I_j)` would converge to `B_J`, `J = {i_1, i_2, ...}`. By Lemma 3.3, Lemma 2 and Lemma 1(a) `β(B_J) = dim Z(B_J; {a}) = dim Z(B_J; {a, g}) = 0`, and so `β(B_(I_j)) -> 0` by Lemma 1(b).
So in every case there is a first `j` with `β(B_(I_j)) ≤ x - k + 1 + 2η`, and for it `β(B_(I_j)) > x - k + 1 ≥ 0`: for `j = 0` because `x < k`, and for `j ≥ 1` because the value before was larger than `x - k + 1 + 2η` and one step lowers it by less than `2η`. Put `K = K_(I_j)`, `B = B_(I_j)`. ∎

## Step 3. Relations that make the limit simple

**Lemma E.** Let `(K, B)` be admissible, `1 ≠ f ∈ K`, and let `1 ≠ s ∈ K` have finite order. The coset `s⟨⟨f⟩⟩` contains an almost special element that is loxodromic relative to `{B}`.

*Proof.* By (J2) there is a special `y ∈ ⟨⟨f⟩⟩`. Suppose first that `y` is loxodromic relative to `{B}`. Then `K` is hyperbolic relative to `{B, ⟨y⟩}`. As `s ∉ ⟨y⟩`, by (J3) and (J2) `sy^k` is loxodromic relative to `{B, ⟨y⟩}`, hence relative to `{B}`, and almost special, for all large `k`.

Otherwise `y ∈ qBq^(-1)` for some `q`. The intersection of all conjugates of `B` is a normal subgroup, finite by (I2), so it is trivial. So `s ∉ rBr^(-1)` for some `r`. Replace `y` by its conjugate by `rq^(-1)`, a special element of `⟨⟨f⟩⟩ ∩ rBr^(-1)`. `K` is hyperbolic relative to `{rBr^(-1)}`. By (J3) and (J2) `sy^k` is loxodromic relative to this family, hence relative to `{B}`, and almost special, for all large `k`. ∎

## Step 4. The theorem

We may assume `x < d - 1`. Let `k - 1 ≤ x < k` with `1 ≤ k ≤ d - 1`, and `0 < η < 1/20`. Take `(K_0, B_0)` from Proposition D, with `d` generators `s_1, ..., s_d` (add trivial ones if necessary). By Lemma 1(b) there is a finite `𝒜_0 ⊆ K_0` such that every infinite quotient of `K_0` that is injective on `𝒜_0` has `β < β(K_0) + η`. Let `f_1, f_2, ...` be the elements of the free group `F_d`.

We construct admissible pairs `(K_m, B_m)` and surjections `K_0 -> K_1 -> ...`, each a finite composition of steps as in Lemma C. All of them are injective on the images of `𝒜_0`. The exponents are so large that all steps together lower `λ` by less than `η`, and `β(B)` by less than `β(B_0)/2`.

*First step: the generators.* For `i = 1, ..., d`, if the image of `s_i` has infinite order, it is conjugate to an element of `B`, or loxodromic relative to `{B}`. Lemma C.2 or C.1 gives a quotient in which it has finite order. After this there are `M_1, ..., M_d ≥ 1` with `s_i^(M_i) = 1`, also in all later groups. This gives `(K_1, B_1)`.

*Step `m + 1`, `m ≥ 1`.* Let `f` be the image of `f_m` in `K_m`. If it has infinite order, make its order finite in the same way, by a quotient in which it stays nontrivial. If now `f ≠ 1`, treat `i = 1, ..., d` one after the other. If `s_i ≠ 1` in the current group, take an almost special `h ∈ s_i⟨⟨f⟩⟩` from Lemma E, and add the relation `h^n = 1` for a large `n` that is prime to `M_i`. This is possible by Lemma C.1, since `c = 1`. Choose `n` so large that `f` stays nontrivial. The result is `(K_(m+1), B_(m+1))`.

If `f ≠ 1`, then `K_(m+1)` is the normal closure of `f`: modulo `f` the relation `h^n = 1` becomes `s_i^n = 1`, and with `s_i^(M_i) = 1` this gives `s_i = 1`, for every `i`.

*The limit.* Let `T` be the direct limit. It has `d` generators, and every element has finite order. It is infinite: a finite group is finitely presented, so otherwise `K_m = T` for large `m`, but `K_m` is infinite. It is simple: let `1 ≠ τ ∈ T` be the image of `f_m`. Then the image of `f_m` in `K_m` and in all later groups is nontrivial, so `K_(m+1)` is its normal closure, and `T` is the normal closure of `τ`. It is not finitely presented: otherwise `T = K_m` for some `m`, and an infinite hyperbolic group has elements of infinite order.

By Lemma 1(b) and Lemma A `β(T) ≥ limsup β(K_m) ≥ limsup λ(K_m, B_m) ≥ λ(K_0, B_0) - η > x - η`. As `K_0 -> T` is injective on `𝒜_0`, `β(T) < β(K_0) + η ≤ λ(K_0, B_0) + 2η ≤ x + 4η`. Now let `4η ≤ ε`. ∎

The Corollary follows, since `d` is arbitrary.

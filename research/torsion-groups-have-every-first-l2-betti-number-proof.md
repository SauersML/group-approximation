---
rg: 2
id: torsion-groups-have-every-first-l2-betti-number-proof
kind: route
title: Relations (u^i g)^n for infinitely many i kill every cocycle at g that vanishes at u, so the first L2-Betti number can be led down to zero in small steps through residually finite hyperbolic groups, and stopped at any value
target: torsion-groups-have-every-first-l2-betti-number
requires: []
---

**Conventions.** `β(G)` is the first L2-Betti number. A *marked group* is a group with `d` chosen generators `s_1, ..., s_d`, that is, a quotient of the free group `F_d`; quotients of a marked group are marked by the images. `K_j -> K` means convergence of marked groups: for every finite set of words, the same words are trivial in `K_j` as in `K` for all large `j`.
`Z(G)` is the space of 1-cocycles `b : G -> ℓ²G`, `b(xy) = b(x) + x b(y)`. It is a closed subspace of `(ℓ²G)^d` through `b ↦ (b(s_i))`, and `dim` is the von Neumann dimension of subspaces invariant under right translations. For a set `E` of words `Z(G; E)` is the space of the `b ∈ Z(G)` with `b(e) = 0` for `e ∈ E`. For infinite `G`, `dim Z(G) = 1 + β(G)`.

**Imported.**

- (I1) *Dehn filling* (Osin, Invent. Math. 168, 2007; Groves--Manning; in this form Osin--Thom, arXiv:1108.2411, Section 2). Let `K` be hyperbolic relative to `{H_λ}`, a finite family. For every finite `𝒜 ⊆ K` there is a finite `ℱ ⊆ K \ {1}` such that for normal subgroups `N_λ` of `H_λ` with `N_λ ∩ ℱ = ∅` and `K' = K/⟨⟨∪ N_λ⟩⟩`: the maps `H_λ/N_λ -> K'` are injective, `K'` is hyperbolic relative to the images, and `K -> K'` is injective on `𝒜`.
- (I2) A hyperbolic group is hyperbolic relative to a finite family of subgroups if and only if the family is almost malnormal and its members are quasiconvex (Bowditch; Osin). If `K` is hyperbolic relative to `{H_λ}`, then `H_λ ∩ qH_μq^(-1)` is finite unless `λ = μ` and `q ∈ H_λ`.
- (I3) *Special elements.* Let `K` be hyperbolic relative to proper subgroups `{H_λ}`, not virtually cyclic, without nontrivial finite normal subgroup. Then there is an element `t` of infinite order such that `K` is hyperbolic relative to `{H_λ} ∪ {⟨t⟩}` (Osin; Arzhantseva--Minasyan--Osin; Osin--Thom, Section 3).
- (I4) *Malnormal special quotient theorem* (Wise; Agol--Groves--Manning, arXiv:1405.0726, Main Theorem). Let `K` be hyperbolic and virtually special, and hyperbolic relative to `{H_λ}`. There are normal subgroups `Ḣ_λ` of finite index in `H_λ` such that `K/⟨⟨∪ N_λ⟩⟩` is hyperbolic and virtually special whenever `N_λ ≤ Ḣ_λ` is normal in `H_λ` and `H_λ/N_λ` is hyperbolic and virtually special. Virtually special groups are residually finite.
- (I5) Finitely presented `C'(1/6)` groups, relators that are proper powers included, are hyperbolic and act properly and cocompactly on CAT(0) cube complexes (Wise, GAFA 14, 2004; for the groups in Lemma 3 also Martin--Steenbock, arXiv:1409.3678, over the free product `⟨u⟩ * ⟨g⟩`, where pieces have length at most `3` and relators at least `2n`), so they are virtually special (Agol, arXiv:1204.2810).
- (I6) *Approximation* (Lück; for limits of sofic groups Osin--Thom, Section 5, with a sketch of proof). Let `K_j -> K` with all `K_j` residually finite, and let `D` be a matrix with entries in the integral combinations of words. Then `dim ker D(K_j) -> dim ker D(K)`, where `D(G)` is the operator given by `D` on `ℓ²G`.

Let `𝒱` be the class of marked groups that are hyperbolic, virtually special, not virtually cyclic, and without nontrivial finite normal subgroup. `F_d ∈ 𝒱`.

## Step 1. Continuity

**Lemma 1.** (a) If `u ∈ G` has infinite order, `dim Z(G; {u}) = β(G)`.

(b) If `K_j -> K` and `E` is finite, then `limsup dim Z(K_j; E) ≤ dim Z(K; E)`. In particular `limsup β(K_j) ≤ β(K)` for infinite `K_j, K` (Pichot).

(c) Let `K` be finitely presented and `K_j = K/⟨⟨v_j^(n_j)⟩⟩` infinite and residually finite, where the image of `v_j` has order exactly `n_j`, and let `K_j -> K`. Then `liminf (β(K_j) + 1/n_j) ≥ β(K)`.

*Proof.* (a) The map `Z(G) -> ℓ²G`, `b ↦ b(u)`, has dense image, since the image contains `(u - 1)ℓ²G`. Its kernel is `Z(G; {u})`. So `dim Z(G; {u}) = 1 + β(G) - 1`.

(b) For `ξ ∈ (ℓ²G)^d` let `b_ξ` be the map on words with `b_ξ(s_i) = ξ_i` and the cocycle rule. Let `r_1, r_2, ...` be the words trivial in `K`, and `D_m` the matrix with `D_m(G) ξ = (b_ξ(r_1), ..., b_ξ(r_m), b_ξ(e))_(e ∈ E)`. The decreasing spaces `ker D_m(K)` have intersection `Z(K; E)`, so `dim ker D_m(K) < dim Z(K; E) + ε` for some `m`. For large `j` the words `r_1, ..., r_m` are trivial in `K_j`,
so `Z(K_j; E) ⊆ ker D_m(K_j)`. The spectral measures of `D_m(K_j)^* D_m(K_j)` have uniformly bounded support, and their moments converge to those for `K`; so they converge weakly, and the mass at `0` is upper semicontinuous. The last statement is the case `E = ∅`.

(c) Let `D` be the matrix of a finite set of relators of `K`, so that `ker D(K) = Z(K)`. By (I6) `dim ker D(K_j) -> 1 + β(K)`. The elements of `ker D(K_j)` are the cocycles `b : K -> ℓ²K_j`. Such a `b` belongs to `Z(K_j)` exactly when `b(v_j^(n_j)) = 0`. Now `b(v_j^(n_j)) = Σ_(k < n_j) v_j^k b(v_j)` is invariant under the image of `⟨v_j⟩`, and the space of these invariant vectors has dimension `1/n_j`.
So `1 + β(K_j) = dim Z(K_j) ≥ dim ker D(K_j) - 1/n_j`. ∎

## Step 2. Many relations with the same exponent

**Lemma 2.** Let `u, g ∈ G`, `n ≥ 2`, and let `I` be an infinite set of integers with `(u^i g)^n = 1` for `i ∈ I`. Suppose that for each `k` with `1 ≤ k < n` the elements `(g u^i)^k`, `i ∈ I`, are pairwise different. If `b ∈ Z(G)` and `b(u) = 0`, then `b(g) = 0`.

*Proof.* Let `ξ = b(g)`. Then `b(u^i g) = u^i ξ`, so `0 = b((u^i g)^n) = Σ_(k=0)^(n-1) (u^i g)^k u^i ξ = u^i Σ_(k=0)^(n-1) (g u^i)^k ξ`. Hence `||ξ||² = - Σ_(k=1)^(n-1) ⟨(g u^i)^k ξ, ξ⟩` for every `i ∈ I`. When `i` runs through `I`, each of the `n - 1` sequences `(g u^i)^k` leaves every finite subset of `G`, so the right side tends to `0`. ∎

**Lemma 3.** For `n ≥ 20` and a set `I` of positive integers let `B_I = ⟨u, g | (u^i g)^n, i ∈ I⟩`.

1. A nonempty reduced word that is trivial in `B_I` contains a subword of a cyclic conjugate of some `(u^i g)^(±n)`, `i ∈ I`, longer than `7/10` of it. So no nontrivial element of the free group `F(u, g)` of length at most `(7/10) n min I` dies in `B_I`.
2. In `B_I` the element `u` has infinite order, and `u^i g` has order exactly `n` for `i ∈ I`.
3. For `1 ≤ k < n` the elements `(g u^i)^k`, `i ∈ I`, are pairwise different in `B_I`.
4. If `I` is finite, `B_I` is hyperbolic and virtually special.
5. If `I` is finite and `𝒜 ⊆ B_I` is finite, `B_I -> B_(I ∪ {i})` is injective on `𝒜` for all large `i`.

*Proof.* The relators are positive words, so they have no common subword with inverses of relators. A common subword of (cyclic conjugates of) powers of `u^i g` and `u^j g`, `i ≠ j`, contains `g` at most once, so it has length at most `2 min(i, j) + 1`. Two different cyclic conjugates of `(u^i g)^n` have a common initial segment without `g`: a common `g` at the same place would make them equal. So pieces are shorter than `2/n ≤ 1/10` of the relators,
and the presentation satisfies `C'(1/10)`. *1.* is Greendlinger's lemma.

*2.* The word `(u^i g)^k`, `1 ≤ k ≤ n/2`, contains at most half of a conjugate of `(u^i g)^n`, and less than `1/10` of the other relators. So it is nontrivial. For `n/2 < k < n` use `(u^i g)^(k-n)`. A power of `u` contains less than `1/10` of a relator.

*3.* Let `i ≠ j`, and `m = k` if `k ≤ n/2`, `m = k - n` otherwise. If `(g u^i)^k = (g u^j)^k`, then `(g u^i)^m (g u^j)^(-m)` is trivial. For `m > 0` its reduced form is `(g u^i)^(m-1) g u^(i-j) g^(-1) (u^(-j) g^(-1))^(m-1)`, and for `m < 0`, with `m' = -m`, it is `(u^(-i) g^(-1))^(m'-1) u^(j-i) (g u^j)^(m'-1)`. Both are nonempty. A positive or negative subword is part of a power of `g u^i` or `g u^j` of exponent at most `n/2`.
So it contains at most half of a conjugate of a relator with the same index, and less than `1/10` of any other. This contradicts 1.

*4.* is (I5). *5.* Replace `𝒜` by `{ab^(-1) : a, b ∈ 𝒜}`; then it is enough that nontrivial elements of `𝒜` stay nontrivial. Represent each nontrivial `a ∈ 𝒜` by a nonempty reduced word that contains no more than half of any relator of `B_I`. If it is trivial in `B_(I ∪ {i})`, by 1. it contains more than `7/10` of the relator with index `i`, which is impossible for large `i`. ∎

## Step 3. Free subgroups through which `K` is generated

**Lemma 4.** Let `K ∈ 𝒱` with generators `s_1, ..., s_d`. There are `u, g_0, ..., g_d ∈ K` that generate `K`, such that for every `l` the group `H = ⟨u, g_l⟩` is a proper subgroup, free with basis `u, g_l`, and `K` is hyperbolic relative to `{H}`.

*Proof.* By (I3), used three times, there are elements `u, v, w` of infinite order such that `K` is hyperbolic relative to `{⟨u⟩, ⟨v⟩, ⟨w⟩}`. Write `y^(±∞)` for the endpoints of `y` in `∂K`. By (I2), for `y, z ∈ {u, v, w}` and `c ∈ K`:

(∗) `c y^(±∞) = z^(±∞)`, for some choice of signs, only if `y = z` and `c ∈ ⟨y⟩`, with equal signs.

Let `n` be large, `h = v^n w^n`, `g_0 = h`, and `g_l = h^(-1) s_l`. These elements and `u` generate `K`. We treat `g = h^(-1) s = w^(-n) v^(-n) s` for an arbitrary `s ∈ K`; the case `g = h` is the same with `g^(-1)` in place of `g` and `s = 1`. All constants below do not depend on `n`.

*Broken geodesics.* A reduced word in `u` and `g` gives a path in the Cayley graph of `K` composed of long pieces `v^(±n)`, `w^(±n)` and connectors. The connectors are: `1`, between `w^(-n)` and `v^(-n)` in `g`, and between `v^n` and `w^n` in `g^(-1)`; and, for the word `g^ε u^k g^η`, the elements `s u^k` (from `v^(-n)` to `w^(-n)`), `s u^k s^(-1)` with `k ≠ 0` (from `v^(-n)` to `v^n`), `u^k` with `k ≠ 0` (from `w^n` to `w^(-n)`), and `u^k s^(-1)` (from `w^n` to `v^n`).
*Claim: for a piece `y^(εn)`, a connector `a` and a next piece `z^(ηn)` the Gromov products `(y^(-εn) | a z^(ηn))_1`, `(y^(-εn) | a)_1` and `(a^(-1) | z^(ηn))_1` are bounded by a constant.* Otherwise we get in the limit, for bounded `k`, an equation `y^(-ε∞) = a z^(η∞)` with a connector `a`, and for unbounded `k` an equation between a translate of `u^(±∞)` by `1`, `s` or `s^(-1)` and `v^(±∞)` or `w^(±∞)`. By (∗) the second is impossible. In the first,
`y = z` is needed, so `a = s u^k s^(-1)` or `u^k` with `k ≠ 0`; then `a ∈ ⟨v⟩` or `a ∈ ⟨w⟩`, which contradicts (∗) for the endpoints of `a`.

So for large `n` the path is a broken geodesic with long pieces and bounded Gromov products at the break points, hence a quasigeodesic with constants that do not depend on `n`. A nontrivial reduced word that contains `g` therefore represents an element of length at least a constant times `n`. So `H = ⟨u, g⟩` is free with basis `u, g`, it is quasiconvex, and it does not contain `v` when `n` is large, since `v ∉ ⟨u⟩`. So `H ≠ K`.

*Malnormality.* Let `c ∈ K` with `H ∩ cHc^(-1) ≠ 1`, and `1 ≠ t` in this intersection. Then `t` has infinite order, and there are two lines at bounded distance `D` from each other, both invariant under a power of `t`: the broken line `ℓ` of a periodic word in `u, g`, starting at an element of `H`, and `ℓ' = c ℓ_1` with `ℓ_1` of the same kind. By (I2), pieces of `ℓ` and `ℓ'` in different cosets of `⟨u⟩, ⟨v⟩, ⟨w⟩` (translated by `s` where necessary) are close to each other only along a bounded length.

Suppose `ℓ` contains a letter `g^(±1)`. A piece of `ℓ` in a coset `a⟨v⟩` has length at least a constant times `n`. The part of `ℓ'` near it cannot contain a complete `v`- or `w`-piece from another coset, so if `ℓ'` had no piece in `a⟨v⟩`, this part would consist of at most three pieces and a bounded rest, and would be too short. So `ℓ'` has a piece in the same coset `a⟨v⟩`. It has only one: consecutive pieces lie in different cosets by the claim above, and between two pieces in the same coset there would be a complete `v`- or `w`-piece of another coset near `a⟨v⟩`. The rest of the part of `ℓ'` near our piece has bounded length by the same count, and all pieces of this kind have the same length. So the two pieces agree up to a bounded length at their ends. The same holds for `w`. Now choose the direction of `ℓ` so that a piece `w^(-n)`
in a coset `a_1⟨w⟩` is followed by a piece `v^(-n)` in `a_2⟨v⟩`, with a common point `p` (inside a letter `g`), and give `ℓ'` the parallel direction. Then `ℓ'` passes `a_1⟨w⟩` and `a_2⟨v⟩` in the negative directions one after the other, with no other long piece between them. In a word in `u^(±1), g^(±1)` a piece `w^(-n)` is always followed by `v^(-n)` in the same letter `g`, with a common point `p'`. As `a_1⟨w⟩ ∩ a_2⟨v⟩` has at most one element, `p = p'`. So `p = a w^(-n) = c a' w^(-n)` with `a, a' ∈ H`, and `c = a a'^(-1) ∈ H`.

If `ℓ` contains only letters `u^(±1)`, so does `ℓ_1` by the argument just given with the roles exchanged. Then `t = a u^k a^(-1) = c a' u^(k') a'^(-1) c^(-1)` with `a, a' ∈ H`, and by (∗) `a^(-1) c a' ∈ ⟨u⟩`, so `c ∈ H`. So `H` is malnormal, and (I2) applies. ∎

## Step 4. Fillings stay in `𝒱`

**Lemma 5.** Let `K ∈ 𝒱` be hyperbolic relative to `{H}`, `H ≠ K`. For every finite `𝒜 ⊆ K` there are a finite `ℱ ⊆ K \ {1}` and a normal subgroup `Ḣ` of finite index in `H` such that for every normal subgroup `N` of `H` with `N ∩ ℱ = ∅` the group `K' = K/⟨⟨N⟩⟩` is infinite, contains `H/N`, is hyperbolic relative to it, has no nontrivial finite normal subgroup, and `K -> K'` is injective on `𝒜`. If moreover `N ≤ Ḣ`, `H/N` is hyperbolic and virtually special, and `β(K') > 0`, then `K' ∈ 𝒱`.

*Proof.* By (I3) there is `t ∈ K` of infinite order such that `K` is hyperbolic relative to `{H, ⟨t⟩}`. Apply (I1) to this family with the trivial subgroup of `⟨t⟩`. So `K'` contains `⟨t⟩`, which is infinite, and it is hyperbolic relative to `{H/N, ⟨t⟩}`, and also relative to `{H/N}` (enlarge `ℱ` for the family `{H}`). Let `Q` be a finite normal subgroup of `K'`. It is centralized by some `t^m`, `m ≥ 1`. For `q ∈ Q` the group `⟨t⟩ ∩ q⟨t⟩q^(-1)` contains `t^m`, so `q ∈ ⟨t⟩` by (I2), and `q = 1`.
The rest is (I4), and `K'` is not virtually cyclic because `β(K') > 0`. ∎

## Step 5. One round

**Proposition 6.** Let `K ∈ 𝒱`, let `𝒜 ⊆ K` be finite and `η > 0`. There are quotients `K = K^0 -> K^1 -> K^2 -> ...`, all injective on `𝒜`, such that `β(K^(j+1)) > β(K^j) - η` for all `j`, `β(K^j) < (1 - 1/(d+1)) β(K) + η` for all large `j`, and `K^j ∈ 𝒱` as long as `β(K^j) > 0`.

*Proof.* Take `u, g_0, ..., g_d` from Lemma 4. Let `ρ_l` be the dimension of the closure of `{b(g_l) : b ∈ Z(K; {u})}`. As `u, g_0, ..., g_d` generate `K`, the map `b ↦ (b(g_l))_l` is injective on `Z(K; {u})`. So `β(K) ≤ Σ ρ_l` by Lemma 1(a), and `ρ_l ≥ β(K)/(d+1)` for some `l`. Let `g = g_l` and `H = ⟨u, g⟩`. Then `dim Z(K; {u, g}) = β(K) - ρ_l ≤ (1 - 1/(d+1)) β(K)`.

By Lemma 1(b) there is a finite set `𝒜' ⊇ 𝒜` such that every quotient `K'` of `K` that is injective on `𝒜'` satisfies `dim Z(K'; {u, g}) < (1 - 1/(d+1)) β(K) + η/2`. Take `ℱ` and `Ḣ` from Lemma 5 for `𝒜'`. Let `n ≥ 20` be a multiple of the index of `Ḣ` in `H` with `1/n < η/2`, and `i_0` so large that by Lemma 3.1 no element of `ℱ` dies in `B_I` when `min I ≥ i_0`. For such `I` let `N_I` be the kernel of `H = F(u, g) -> B_I`, and `K_I = K/⟨⟨N_I⟩⟩`.
All `n`-th powers of elements of `H` lie in `Ḣ`, so `N_I ≤ Ḣ`. So `K_I` is injective on `𝒜'` and contains `B_I`; and `K_I ∈ 𝒱` if `I` is finite and `β(K_I) > 0`, by Lemma 3.4.

*Small steps.* Let `I` be finite. `K_I` is hyperbolic relative to `B_I`. By Lemma 3.5 the kernel of `B_I -> B_(I ∪ {i})` avoids any given finite set of nontrivial elements when `i` is large. So by (I1), `K_(I ∪ {i}) -> K_I` as marked groups when `i -> ∞`. The groups are finitely presented, infinite, and residually finite by (I4), and `u^i g` has order `n` in `K_(I ∪ {i})`. By Lemma 1(c) `β(K_(I ∪ {i})) > β(K_I) - 1/n - η/2 > β(K_I) - η` for all large `i`. For `I = ∅`, where `K_∅ = K` and `B_∅ = H`, the same argument applies.
Choose in this way `i_0 ≤ i_1 < i_2 < ...`, and put `K^j = K_({i_1, ..., i_j})`.

*The limit.* Let `J = {i_1, i_2, ...}`. The groups `K^j` converge to `K_J`, which contains `B_J`. By Lemma 3.3 and Lemma 2 every `b ∈ Z(K_J)` with `b(u) = 0` satisfies `b(g) = 0`. So by Lemma 1(a) `β(K_J) = dim Z(K_J; {u}) = dim Z(K_J; {u, g}) < (1 - 1/(d+1)) β(K) + η/2`. By Lemma 1(b) `β(K^j) < (1 - 1/(d+1)) β(K) + η` for all large `j`. ∎

## Step 6. The theorem

Let `0 ≤ x < d - 1`. We construct quotients `F_d = K_0 -> K_1 -> K_2 -> ...` in `𝒱` with `x < β(K_m) ≤ x + 2^(-m)` for `m ≥ 1`. Let `f_1, f_2, ...` be the elements of `F_d`. For each `m` let `𝒜_m ⊆ K_m` be a finite set such that every quotient of `K_m` that is injective on `𝒜_m` has `β < β(K_m) + 2^(-m)` if it is infinite (Lemma 1(b)); let `𝒜_m` also contain the images of `𝒜_0, ..., 𝒜_(m-1)`. All later maps will be injective on `𝒜_m`.

*Torsion.* Suppose that `K_m` is given, `β(K_m) > x`. If the image `f` of `f_(m+1)` in `K_m` has infinite order, `K_m` is hyperbolic relative to `{E(f)}`, where `E(f)` is the maximal virtually cyclic subgroup that contains `f` (Osin; Osin--Thom, Section 2); it is proper. For suitable multiples `M` of a fixed integer, `⟨f^M⟩` is normal in `E(f)` and lies in the subgroup `Ė(f)` of Lemma 5, and for large `M` it avoids a given finite set of nontrivial elements. So for large such `M` the group `K' = K_m/⟨⟨f^M⟩⟩` is injective on `𝒜_m`,
`f` has order `M` in it, and these groups converge to `K_m` as `M -> ∞`. They are hyperbolic and virtually special by (I4), since `E(f)/⟨f^M⟩` is finite, and infinite by Lemma 5 with `H = E(f)`. By Lemma 1(c) `β(K') > x` for large `M`. So `K' ∈ 𝒱` by Lemma 5. If `f` has finite order put `K' = K_m`.

*Descent.* Put `θ = 2^(-m-1)`. Apply Proposition 6 to `K'` with a small `η ≤ θ` and the image of `𝒜_m`, then to a group `K^j` with large `j` obtained from it, and so on, always injective on the images of `𝒜_m`. As long as all values stay above `x + θ`, the groups stay in `𝒱`, and each round replaces the value `β` by one smaller than `(1 - 1/(d+1)) β + η`. If `(d + 1) η < θ`, this cannot go on for ever. So there is a first group in the resulting sequence with `β ≤ x + θ`. The group before it has `β > x + θ`, and one step lowers `β` by less than `η ≤ θ`.
So this first group has `x < β ≤ x + θ`. It lies in `𝒱`. Call it `K_(m+1)`. (If `β(K') ≤ x + θ` already, put `K_(m+1) = K'`.)

*The limit.* Let `T` be the direct limit of the `K_m`. It has `d` generators. Every `f_m` has finite order in `K_m`, so `T` is a torsion group. It is infinite: a finite group is finitely presented, so if `T` were finite, `K_m = T` for large `m`, but `K_m` is infinite. By Lemma 1(b) `β(T) ≥ limsup β(K_m) ≥ x`. The map `K_m -> T` is injective on `𝒜_m`, so `β(T) < β(K_m) + 2^(-m) ≤ x + 2^(1-m)` for every `m ≥ 1`. Hence `β(T) = x`. ∎

## Step 7. The Corollary

Let `G` have `d` generators and suppose they satisfy a nontrivial relation. If `G` is finite, `β(G) = 0 < d - 1`. If `G` is infinite, take for `r = y_1 ... y_k` a shortest nonempty reduced word that is trivial in `G`. Then `r` is cyclically reduced, and its initial subwords `w_0 = 1, w_1, ..., w_(k-1)` represent different elements of `G`, while `w_k = w_0` in `G`. The space `Z(G)` lies in the kernel of `ξ ↦ b_ξ(r)`.
Let `s_i` occur in `r`, let `ξ_i = δ_1`, and let the other entries be `0`. A letter `y_j = s_i` contributes `+δ_(w_(j-1))` to `b_ξ(r)`, and a letter `y_j = s_i^(-1)` contributes `-δ_(w_j)`. Contributions of the same sign sit at different elements; contributions of opposite sign could sit at the same element only if `s_i^(-1)` and `s_i` were cyclically adjacent in `r`. So `b_ξ(r) ≠ 0`, hence `dim Z(G) < d` and `β(G) < d - 1`. This gives 1, with the free group for the value `d - 1`, and 2.
For 3 take the groups `T` for `x ∈ [0, d-1)`; orbit equivalent free p.m.p. actions force equal values of `β` (Gaboriau, Publ. Math. IHÉS 95, 2002). ∎

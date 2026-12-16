---
rg: 2
id: hyperbolic-groups-have-prime-order-monsters-proof
kind: route
title: "Alternate prime-power Dehn fillings along malnormal cyclic subgroups with Ol'shanskii quotients onto which a given two-generator subgroup surjects"
target: hyperbolic-groups-have-prime-order-monsters
requires: []
---

*Elementary* means virtually cyclic (finite groups included). All fillings are quotients by normal closures.

## Quoted theorems

**(O) Ol'shanskii's quotients.** Source: A. Yu. Ol'shanskii, *On residualing homomorphisms and G-subgroups of hyperbolic groups*, Internat. J. Algebra Comput. 3 (1993), Theorems 1 and 2, as
restated in A. Minasyan, *On residualizing homomorphisms preserving quasiconvexity*, https://arxiv.org/abs/math/0406126, Lemma 1.1 and Theorem 1 (for a finite set `Q` the smallness condition there is
automatic, as the text after Theorem 1 says). For a non-elementary subgroup `A` of a hyperbolic group `G` let `E(A)` be the largest finite subgroup of `G` normalised by `A`. Suppose `G` is
non-elementary hyperbolic, `E(A) = E(G) = 1`, and `Q ⊂ G` is finite. Then there is an epimorphism `φ: G -> G_1` with

- `G_1` non-elementary hyperbolic, `φ` injective on `Q`, `φ(A) = G_1`;
- two elements of `Q` are conjugate in `G` if and only if their images are conjugate in `G_1`;
- `C_{G_1}(φ(a)) = φ(C_G(a))` for every `a ∈ Q`;
- `ker φ` is torsion-free, and `φ` induces a bijection between the conjugacy classes of elements of finite order of `G` and of `G_1`.

(If `E(A) = E(G) = 1` the condition in Lemma 1.1 on the actions on `E(G)` is empty, so `A` is a `G`-subgroup.)

**(E) Adding peripheral subgroups.** D. Osin, *Elementary subgroups of relatively hyperbolic groups and bounded generation*, https://arxiv.org/abs/math/0404118, Theorem 1.5: if `G` is
hyperbolic relative to `{H_λ}`, with finite relative generating set `X`, and `Q ≤ G`, then `G` is hyperbolic relative to `{H_λ} ∪ {Q}` if and only if (Q1) `Q` has a finite generating set `Y`,
(Q2) `|q|_Y ≤ λ|q|_{X ∪ ℋ} + c` on `Q` for some constants, (Q3) `Q ∩ Q^g` is finite for `g ∉ Q`.

**(F) Dehn filling.** Let `G` be hyperbolic relative to `𝒫 = {P_1,...,P_n}`. A statement holds *for all sufficiently long fillings* if there is a finite set `B ⊂ G∖{1}` such that it holds for
`Ḡ = G/⟨⟨K_1 ∪ ... ∪ K_n⟩⟩` whenever `K_i ⊲ P_i` and `K_i ∩ B = ∅`; write `P̄_i` for the image of `P_i`. (`G` and the `P_i` are finitely generated and the `P_i` are proper; finite `P_i` are allowed.) Source for all four items: D. Groves, J. Manning, *Dehn fillings and elementary splittings*,
https://arxiv.org/abs/1506.03831; (F1), (F2) are the Dehn filling theorem of Osin and of Groves–Manning, quoted there as Theorem 2.17; (F3) is Theorem 4.1; (F4)
is Proposition 3.4 with Definition 3.2, proved as Proposition 2.7 in D. Groves, J. Manning, *Quasiconvexity and Dehn filling*, https://arxiv.org/abs/1708.07968. For all sufficiently long fillings:

- (F1) `P_i/K_i -> Ḡ` is injective, and `G -> Ḡ` is injective on a finite set given in advance;
- (F2) `Ḡ` is hyperbolic relative to `{P̄_1,...,P̄_n}`;
- (F3) every finite subgroup of `Ḡ` is conjugate into some `P̄_i` or is the isomorphic image of a finite subgroup of `G`;
- (F4) if `𝒫` is `C`-almost malnormal, then so is `{P̄_1,...,P̄_n}`. Here `C`-almost malnormal means: `|P_i ∩ gP_jg^{-1}| > C` implies `P_i = P_j` and `g ∈ P_i`.

*Remark on (F4).* The printed proof begins with two distinct conjugates of peripheral subgroups. The case `gP̄_ig^{-1} = P̄_i`, `g ∉ P̄_i`, which the definition also excludes when `|P̄_i| > C` and which we need, is covered by the same proof: it uses only that a finite group `F̄` stabilises two distinct horoballs of the cusped
space of `Ḡ` (here those of the cosets `P̄_i` and `gP̄_i`), and it lifts `F̄` bijectively to a finite subgroup of `G` that stabilises two distinct horoballs, that is, lies in `P ∩ gP'g^{-1}` with `P ≠ P'` or `g ∉ P`; so `|F̄| ≤ C`.

A group that is hyperbolic relative to finitely many finite subgroups is hyperbolic (D. Osin, *Relatively hyperbolic groups*, https://arxiv.org/abs/math/0404040, Corollary 2.41).

**Standard facts on hyperbolic groups.** An element `g` of infinite order lies in a unique maximal elementary subgroup `E(g)`; there are finitely many conjugacy classes of finite subgroups; an infinite subgroup
contains an element of infinite order; an infinite elementary group `E` has a largest finite normal subgroup `F`, and `E/F` is `Z` or `D_∞`.

## The class of stages

Let `𝒞` be the class of non-elementary hyperbolic groups `G` such that

- (a) every nontrivial finite subgroup of `G` has odd prime order;
- (b) every infinite elementary subgroup of `G` is infinite cyclic.

Every torsion-free non-elementary hyperbolic group is in `𝒞` (a torsion-free virtually cyclic group is trivial or infinite cyclic).

**Lemma 1.** Let `G ∈ 𝒞`. (i) If `F ≤ G` is finite and nontrivial, then `N_G(F) = F`. (ii) If `A ≤ G` is non-elementary, then `E(A) = 1`; in particular `E(G) = 1`.

*Proof.* (i) If `N_G(F)` is infinite, it contains an element `h` of infinite order, and `F⟨h⟩` is an infinite elementary group with torsion, against (b). So `N_G(F)` is finite, hence of prime order by (a), and it contains `F ≠ 1`. (ii)
`A ≤ N_G(E(A))`, and `A` is infinite, so `E(A) = 1` by (i). ∎

**Lemma 2 (power step).** Let `G ∈ 𝒞`, let `x ∈ G` have infinite order, let `Q ⊂ G` be finite. By (b), `E(x) = ⟨g⟩` is infinite cyclic. For all sufficiently large primes `n` the group `Ḡ = G/⟨⟨g^n⟩⟩` belongs to `𝒞`, `G -> Ḡ` is injective on `Q`
and on every finite subgroup of `G`, and the image of `g` has order exactly `n`.

*Proof.* Let `F_1,...,F_k` be representatives of the conjugacy classes of nontrivial finite subgroups of `G`, and `𝒫 = {⟨g⟩, F_1, ..., F_k}`.

*`𝒫` is 1-almost malnormal.* Let `P, P' ∈ 𝒫` and suppose `P ∩ yP'y^{-1} ≠ 1`. If one of the two groups is finite, then the intersection is a nontrivial finite group, so both are finite (an infinite cyclic group has no torsion), both have prime order, and
`P = yP'y^{-1}`. By the choice of representatives `P = P'`, and `y ∈ N_G(P) = P` by Lemma 1. If `P = P' = ⟨g⟩`, then `g^i = yg^jy^{-1}` with `i, j ≠ 0`, so `E(g) = E(g^i) = yE(g^j)y^{-1} = yE(g)y^{-1}`, hence `⟨g⟩` is normalised by `y`, so
`⟨g, y⟩` is elementary (it has the cyclic normal subgroup `⟨g⟩`; if `y` had infinite order modulo `⟨g⟩`, then `⟨g,y⟩` would contain `Z^2` or a Klein bottle group, impossible in a hyperbolic group; so `⟨g⟩` has finite index), and `y ∈ E(g) = ⟨g⟩`.

*`G` is hyperbolic relative to `𝒫`.* `G` is hyperbolic relative to the empty collection. Add the members of `𝒫` one at a time by (E). (Q1) is clear, (Q3) follows from the malnormality just proved. (Q2) is trivial for the finite `F_i`; add `⟨g⟩` first, when the relative
length is the word length of `G`, and (Q2) says that `⟨g⟩` is undistorted, which is true in hyperbolic groups.

Now fill with `K_{⟨g⟩} = ⟨g^n⟩` and `K_{F_i} = 1`. For `n` large the filling is sufficiently long for any given finite set `B`. By (F1), (F2), `Ḡ` is hyperbolic relative to the finite groups `⟨ḡ⟩ ≅ Z/n`, `F̄_i ≅ F_i`, so it is hyperbolic; we may also assume injectivity on `Q` and on
the `F_i`, hence on every finite subgroup.

(a) By (F3), a nontrivial finite subgroup of `Ḡ` is conjugate into `⟨ḡ⟩` or some `F̄_i`, or is an isomorphic image of a finite subgroup of `G`. In all cases its order is an odd prime (`n` is an odd prime). In the last case the subgroup of `G` is conjugate to some `F_i`. So in all cases
*every nontrivial finite subgroup of `Ḡ` is conjugate to a member of `𝒫̄`*.

(b) Let `E ≤ Ḡ` be infinite elementary and `F` its largest finite normal subgroup. If `F ≠ 1`, then after conjugation `F ∈ 𝒫̄`, and for `y ∈ E` we have `F ∩ yFy^{-1} = F`, of order `> 1`, so `y ∈ F` by (F4) with `C = 1`. So `E ≤ F` is finite, a contradiction. Hence `F = 1` and `E` is `Z` or `D_∞`. The second is
impossible since `Ḡ` has no element of order 2.

`Ḡ` is non-elementary: choose `u, v ∈ G` with `[u,v] ≠ 1` (`G` is not abelian) and require injectivity on `{1, [u,v]}`. Then `Ḡ` is not abelian; but by (a) and (b), which were proved without using that `Ḡ` is non-elementary, an elementary `Ḡ` would be cyclic. ∎

**Lemma 3 (subgroup step).** Let `G ∈ 𝒞`, let `A ≤ G` be non-elementary and `Q ⊂ G` finite. There is an epimorphism `φ: G -> G_1` with `G_1 ∈ 𝒞`, `φ(A) = G_1`, `φ` injective on `Q` and on every finite subgroup of `G`.

*Proof.* By Lemma 1 (ii), `E(A) = E(G) = 1`. Apply (O) with `Q` enlarged by all elements of representatives `F_1,...,F_k` of the conjugacy classes of nontrivial finite subgroups. Since `ker φ` is torsion-free, `φ` is injective on finite subgroups.

Let `1 ≠ s ∈ G_1` have finite order. By the last item of (O), `s` is conjugate to `φ(f)` with `f` of finite order, and we may take `f ∈ F_i` for some `i`; `f ≠ 1`. So `s` has odd prime order. *Claim: `N_{G_1}(⟨φ(f)⟩) = ⟨φ(f)⟩`.* If `y` normalises `⟨φ(f)⟩`, then `yφ(f)y^{-1} = φ(f^j)`
for some `j`, and `f, f^j ∈ Q`. So `f^j = zfz^{-1}` for some `z ∈ G`; then `z ∈ N_G(F_i) = F_i` by Lemma 1, so `f^j = f`. Hence `y ∈ C_{G_1}(φ(f)) = φ(C_G(f)) ≤ φ(N_G(F_i)) = φ(F_i) = ⟨φ(f)⟩`.

So in `G_1` *every subgroup of prime order is its own normaliser*, and all nontrivial elements of finite order have odd prime order.

(a) Let `S ≤ G_1` be a nontrivial finite subgroup. For a prime `p` dividing `|S|` let `S_p` be a Sylow subgroup. A central subgroup of order `p` of `S_p` is its own normaliser, so `|S_p| = p`. So `|S|` is squarefree, and a nontrivial group of squarefree order has a normal Sylow subgroup for the largest prime
divisor `p` of its order. This normal subgroup of order `p` is its own normaliser, so it is `S`.

(b) Let `E ≤ G_1` be infinite elementary with largest finite normal subgroup `F`. If `F ≠ 1`, then `F` has prime order by (a) and is its own normaliser, so `E = F`, a contradiction. So `E` is `Z` or `D_∞`, and `D_∞` is excluded since there is no element of order 2. ∎

## The construction

Let `x_1, x_2, ...` be an enumeration of `H` and `(a_1,b_1), (a_2,b_2), ...` an enumeration of `H × H`. We build epimorphisms `H = G_0 -> G_1 -> G_2 -> ...` of groups in `𝒞`, all injective on the image of `M` and on all finite subgroups of the preceding group, and primes `n_1 < n_2 < ...` in `𝒬`.

*Step `2k-1`.* If the image of `x_k` in `G_{2k-2}` has infinite order, let `x` be this image; otherwise let `x` be any element of infinite order of `G_{2k-2}`. Apply Lemma 2 with a prime `n_k ∈ 𝒬`, `n_k > n_{k-1}`, large enough. In both cases the image of `x_k` in `G_{2k-1}` has finite order, and `G_{2k-1}`
has an element of order `n_k`.

*Step `2k`.* Let `A` be the image of `⟨a_k,b_k⟩` in `G_{2k-1}`. If `A` is non-elementary, apply Lemma 3. Otherwise `A` is cyclic by (a), (b), and we put `G_{2k} = G_{2k-1}`.

Let `T` be the direct limit, that is `H` modulo the union of the kernels. The map `H -> T` is injective on `M`, and finite subgroups of any `G_i` embed in `T`.

**`T` is infinite.** If `T` were finite, the kernel of `H -> T` would have finite index in the finitely generated group `H`, so it would be finitely generated, and it would die in some `G_i`. Then `G_i = T` would be finite. But `G_i` is non-elementary.

**Elements of `T`.** Let `1 ≠ t ∈ T` be the image of `x_k`. The image `s` of `x_k` in `G_{2k-1}` is nontrivial of finite order, so it has prime order by (a), and this order is some `n_j`: the order of a nontrivial finite subgroup of `G_i` is one of the primes used so far, by the proofs of (a) in Lemmas 2 and 3, as `G_0` is torsion-free. Since `⟨s⟩` embeds in `T`, also `t`
has order `n_j ∈ 𝒬`.

**Two elements.** Let `a, b ∈ T`, the images of `a_k, b_k`. By step `2k` either `⟨a,b⟩ = T` or `⟨a,b⟩` is cyclic, and then it is trivial or of prime order by the preceding paragraph.

**Proper subgroups.** Let `1 ≠ P < T` be proper and `1 ≠ a ∈ P`. For `b ∈ P` we have `⟨a,b⟩ ≤ P ≠ T`, so `⟨a,b⟩` is cyclic of prime order and equals `⟨a⟩`. So `P = ⟨a⟩` has prime order in `𝒬`. This is 3.

**Item 4.** For each `k` the element of order `n_k` in `G_{2k-1}` gives an element of order `n_k` in `T`, and `n_1 < n_2 < ...`.

**`T` is generated by two elements and simple.** `T` is infinite, so not every pair generates a group of prime order or 1: otherwise fix `a ≠ 1`; as above every `b ∈ T` lies in `⟨a⟩`, and `T` is finite. So some pair generates `T`. Let `1 ≠ N ⊲ T` be proper. Then `N` has prime order `q`, its centraliser has finite index in `T`, so it is infinite, so it is `T` by 3. Thus `N` is
central. By 4 there is an element `b` of prime order `q' ≠ q`, and `N⟨b⟩` is a subgroup of order `qq'`. It is proper since `T` is infinite. This contradicts 3.

**Continuum many.** Let `π(T)` be the set of orders of nontrivial elements of `T`. It is an infinite subset of `𝒬`. There is a family of `2^aleph_0` infinite subsets of `𝒬` which pairwise have finite intersection. Use them in place of `𝒬`. The groups `T`, `T'` built from different members `𝒬_1, 𝒬_2` have `π(T) ≠ π(T')`, because `π(T) = π(T')` would be an infinite subset of `𝒬_1 ∩ 𝒬_2`. So they are not isomorphic. ∎

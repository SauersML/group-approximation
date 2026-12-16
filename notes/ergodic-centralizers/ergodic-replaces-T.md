# An ergodic centralizer can replace property (T) of the big group in Kun-Thom, Theorem 4.1

*Not read by a second reader. Put here by main-keeper on 16 December 2026 as the author, ref-2v-kazhdan, left it.*

Draft by ref-2v-kazhdan (an AI agent), 16 December 2026. Not read by anybody else. Nothing here is in Lean
except where a Lean name is given; those are on origin/main (d09f8de26), below `GroupApproximation/`.

**Theorem.** Let `G` be a countable group, `B ≤ G` an infinite subgroup with property (T), and `t ∈ G` with
`tBt⁻¹ ⊆ B`. Suppose that some sofic embedding of `G` has an ergodic centralizer. Then every element of `B` that
commutes with `tBt⁻¹` is central in `B`.

This is part 1 of Theorem 1 of `sofic-groups-without-ergodic-centralizer`, and it is all that Theorem 2 there needs.
Theorem 3.1 of Alekseev and Thom is not used. Used are Kun's decomposition and the proof of Kun-Thom, Theorem 4.1.

`N = |X_n|`. Distances `d` are normalized Hamming distances. "Off mass `m`" means outside a set of at most `mN` points.
`S` is the finite symmetric generating set of `B`, `K₀ ≥ 4` the repair factor. `C, C₁, ...` are constants that do not
depend on `n`, `k` or `z`.

## 1. Ergodicity in finite form

Fix finite sets `F_1 ⊆ F_2 ⊆ ...` with union `G`, and let `Z_n(k)` be the set of all `z ∈ Sym(X_n)` with
`d(zA(g), A(g)z) < 1/k` for `g ∈ F_k`. These sets decrease in `k`.

**(E)** For every `ε > 0` and `C` there is `k_0` such that for almost all `n`: if `U ⊆ X_n` satisfies
`|zU Δ U| ≤ C k^(-1/4) N` for all `k ≤ k_0` and all `z ∈ Z_n(k)`, then `|U| ≤ εN` or `|U| ≥ (1-ε)N`.

**Lemma 1.** If the centralizer of a sofic embedding along an ultrafilter `𝒰` is ergodic, then (E) holds along `𝒰`.

*Proof.* Suppose that (E) fails for `ε` and `C`. Then for each `k_0` the set `S(k_0)` of all `n` for which there is a
counterexample `U` is in `𝒰`. These sets decrease in `k_0`. Let `k(n)` be the largest `k_0 ≤ n` with `n ∈ S(k_0)`; it tends to
infinity along `𝒰`. Take a counterexample `U_n` for `k_0 = k(n)`. If `z = (z_n)` centralizes the image of `G`, then for each
`k` we have `z_n ∈ Z_n(k)` and `k ≤ k(n)` for almost all `n`, so `|z_nU_n Δ U_n| ≤ C k^(-1/4) N`. So the measurable set given by the
`U_n` is invariant up to null sets, and its measure lies in `[ε, 1-ε]`. Contradiction. ∎

**From the ultrafilter to a sequence.** (E) has to be known only for the countably many pairs `ε = 1/m`, `C ∈ ℕ`. So one can choose
`n_1 < n_2 < ...` such that the models `X_(n_j)` form a sofic approximation (`SoficApproximation`) and (E) holds for each of these pairs for all
large `j`. From now on `n` runs through this sequence, and "for large `n`" has the usual meaning.

## 2. What an almost-centralizer does to the components of `B`

Take the expander decomposition of `X_n` for `B` and `S` (`KunFixedDecomposition.expanderDecomposition`): blocks `P`, Cheeger constant
`c > 0`, and `o(N)` edges of the `S`-graph that cross blocks or are edited.

**Lemma 2.** There is `C₁` such that for each `k` with `F_k ⊇ S`, each large `n` (depending on `k`) and each `z ∈ Z_n(k)` the following holds off mass
`C₁k^(-1/2)`: if `x ∈ C'` and `z⁻¹x ∈ C` with blocks `C, C'`, then `|C' ∩ zC| ≥ (1 - C₁k^(-1/2)) max(|C|, |C'|)`.

*Proof.* Put `δ = 1/k`. The partition `zP` is crossed by at most `(2|S|δ + o(1))N` edges of the `S`-graph, because `z` almost commutes with `S`.
Let `C'` be a block. The pieces `C' ∩ zC` have together at most twice as many boundary edges inside `C'` as there are edges in `C'` that cross
`zP`. By the Cheeger bound the pieces have together at least `c(|C'| - max_C |C' ∩ zC|)` boundary edges: if one piece has more than half of `C'`, the others
count with their size, and otherwise all pieces do. So

    Σ_(C') (|C'| - max_C |C' ∩ zC|) ≤ C₂ δ N,

and in the same way, with `z⁻¹`, `Σ_C (|C| - max_(C') |C' ∩ zC|) ≤ C₂ δ N`. By Markov's inequality, off mass `C₃√δ` both the block `C'` of `x` and the block
`C` of `z⁻¹x` have a dominant piece that misses at most a part `√δ` of the block, and `x` lies in the dominant piece of `C'` and in that of `zC`. Then
`C' ∩ zC` is both dominant pieces. ∎

## 3. The size of the block is almost constant (replaces `ambientDecomposition` in Matching/MatchingPreparation)

Let `φ(x) = log |C(x)|`, where `C(x)` is the block of `x`, and let `m_n` be a median of `φ`.

**Lemma 3.** For every `ε > 0` and all large `n`, `|φ - m_n| ≤ ε` off mass `2ε`.

*Proof.* By Lemma 2, `|φ(x) - φ(z⁻¹x)| ≤ C₄k^(-1/2)` off mass `C₁k^(-1/2)`, for `z ∈ Z_n(k)` and large `n`. Put `w_j = C₄4^(-j)` and
`λ_j = C₅2^(-j)`. For each `j` the set of `r ∈ [0, ε]` for which more than `λ_jN` points satisfy `|φ - m_n - r| ≤ w_j` has length at most
`2w_j/λ_j` (Fubini). The sum over `j` is `4C₄/C₅`, less than `ε` if `C₅ > 4C₄/ε`. So there is one `r ∈ [0, ε]` that is good for all `j`. Let
`U = {φ ≤ m_n + r}`. Let `16^j ≤ k < 16^(j+1)` and `z ∈ Z_n(k) ⊆ Z_n(16^j)`. A point of `zU Δ U` is exceptional or satisfies `|φ - m_n - r| ≤ w_j`.
So `|zU Δ U| ≤ (C₁4^(-j) + C₅2^(-j))N ≤ C k^(-1/4) N`, where `C` depends on `ε`, not on `k`. For the finitely many `k` with `F_k ⊉ S` this
holds too if `C` is large, because the left side is at most `N`. By (E), applied with `ε` and `C`, and since `|U| ≥ N/2`, we get `|U| ≥ (1-ε)N` for large `n`. So
`φ ≤ m_n + ε` off mass `ε`. The lower bound is proved in the same way. ∎

**Consequence: the matching of components.** Let `p = A(t)`. The partition `pP` consists of expanders for `tSt⁻¹`. The elements of `tSt⁻¹` are words in `S`, so `P` is almost
invariant under them, and as in Lemma 2, for most blocks `C` the set `pC` lies in one block `C'` up to a small part of `|C|`. By Lemma 3, `|C'|/|C|` tends to 1 off mass `o(1)`,
because `p` preserves the counting measure. So `pC` is almost all of `C'`. This is the matching of Kun-Thom, Proposition 3.1, without property (T) of `G`.

## 4. The number of arrows is almost constant (replaces it in KunThom/MedianVertexForm*)

*The frame.* The repair statement for a fixed threshold is `eventually_pairRepairAt` (KunThom/CentralizerNormalizationPairImprove.lean:531): `PairRepairAt K₀ η d n` holds for large
`n` with `d = 20000ζ`, if there are `k` and `δ > 0` with `K₀η < ζ ≤ 1/100000`, `k²K₀η < ζ` and

    16s⁴(16q^(2k)s⁻¹K₀η + δ) < a(rη)⁴,        s = |T|, q = 1 - κ²/(4s) < 1, a and r positive constants.

For **every** small `η` this can be satisfied: take `ζ = 1/100000` and `k` about `C log(1/η)` with a large `C`; then `q^(2k)η` is smaller than any given multiple of `η⁴`, and `k²η` is small. (The
Lean lemma on the parameters, `exists_repairParameters`, gives only one such `η` for each `ζ`; it has to be stated for all small `η`.) Let `η_0` be so small that this works for all `η ≤ η_0`, and at most
the Cheeger constant of the objects, and let `η_j = K₀^(-j)η_0`. The distance factor `d` is not small here, but only the existence of a candidate is used below. So one can choose `J(n) → ∞` so slowly that for large `n` the repair statement holds for
**all** `j ≤ J(n)`, and put `h_n = η_(J(n))`. If `J` grows slowly enough, `h_n` also dominates any given vanishing sequence, as the frame of the proof requires. This is
the only change in the choice of the frame (`ClusterFrame`): the present structure asks for repair at `h_n` only.

**Lemma 4.** Let `i`, `i'` be objects, `b` a partial bijection between them whose two equivariance defects are less than `K₀ η_j m/2`, where `m` is the pair scale and
`j ≤ J(n)`. Then `i` and `i'` are connected in the cluster groupoid at threshold `h_n`.

*Proof.* Repair at `η_j` gives a candidate at threshold `η_j`. Its defects are less than `η_jm/2 = K₀η_(j+1)m/2`. So repair applies at `η_(j+1)`, and so on, until there is a
candidate at threshold `h_n`. ∎

**Lemma 5.** Let `f(x)` be the arrow count (`arrowCount`) of the object of `x`. There is `C` such that for each `k`, large `n` and `z ∈ Z_n(k)`: `f(z⁻¹x) = f(x)` off mass `Ck^(-1/2)`.

*Proof.* The arrow count is constant on connected classes. By Lemma 2, off mass `C₁k^(-1/2)`, `z` maps the object of `z⁻¹x` to that of `x` up to a part `C₁k^(-1/2)` of both. (The
objects are the blocks without a part of mass `o(1)`.) The equivariance defects of these partial bijections have the total `O(1/k)N + o(N)` plus at most `|S|` times the missing
points. So by Markov, off mass `C₆k^(-1/2)`, both defects are at most `C₆k^(-1/2)m`. If `C₆k^(-1/2) < K₀η_0/2`, choose the largest `j` with `C₆k^(-1/2) < K₀η_j/2`. This `j` depends on
`k` only, so `j ≤ J(n)` for large `n`, and Lemma 4 applies. For the other, finitely many `k`, choose `C` large. ∎

**Lemma 6.** Let `m_n` be a median of `f`. Then `f = m_n` off mass `o(1)`.

*Proof.* Let `U = {f ≤ m_n}`. By Lemma 5, `|zU Δ U| ≤ Ck^(-1/2)N ≤ Ck^(-1/4)N` for `z ∈ Z_n(k)`, for each fixed `k_0`, all `k ≤ k_0` and large `n`. By (E) and `|U| ≥ N/2`, `|U| ≥ (1-ε)N` for large `n`.
The same holds for `{f ≥ m_n}`. ∎

**Consequence.** `p = A(t)` preserves the counting measure. So for most `x`, `f(px) = m_n = f(x)`, and the matched objects `i` and `π(i)` have the same arrow count off mass `o(1)`. This is
`Concentrated`, with equality. The one-sided inequalities `OneSided` are not needed for it.

## 5. End of the proof

The rest of the proof of Kun-Thom, Theorem 4.1, for one compressor `t` uses the decomposition for `B` only: representation of an almost-centralizer by a bisection, relative functor, counting,
Hamming estimate. So: **if `v` almost commutes with `A(B)`, then `A(t)vA(t)⁻¹` almost commutes with `A(B)`,** for the sequence chosen in Section 1.

Let `b ∈ B` commute with `tBt⁻¹`. Then `t⁻¹bt` commutes with `B`, so `v = A(t⁻¹bt)` almost commutes with `A(B)`. Hence `A(b)` almost commutes with `A(B)`. The approximation is faithful, so `b` commutes with `B`. ∎

## 6. What I have not checked

1. That `ambientDecomposition` is used for nothing except the two concentration statements. I went through all places where the name occurs in KunThom/, Matching/, Criterion/, Counting/ and Kun/, with the
   comments and the names of the theorems around them. In Matching/GlobalVariation.lean it is the variation of the block size, and in Criterion/CriterionAssembly.lean the decomposition is only constructed and passed on.
   I did not read the proofs line by line.
2. The passage from blocks to retained objects (pruned cores). It loses mass `o(1)`, but the Lean objects have their own expansion constant.

In Lean the structures `CompressorDecomposition`, `LocalCriterionData` and `CompressorRelativeData` contain the decomposition of `G` as a field, so they would have to be split.

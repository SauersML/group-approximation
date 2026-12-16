---
rg: 2
id: op-hadwiger-zero-one-all-dims-proof
kind: route
title: Put a random part of the other coordinates above a largest facet; independent random bijections round this, and the weight of the sign vector handles spread zero sets
target: op-hadwiger-zero-one-all-dims
requires: [op-zero-one-bodies-scheme-lemma]
---
Notation as in the claim and in [[op-zero-one-bodies-scheme-lemma]] (parts 1 and 2 of which are used). For a facet `N` let `R = V\N`. For `S ⊆ R` fix an order `π_S` with the elements of `S` at the top, then those of `N`, then those of `R\S`. By part 2 of the lemma, a facet `F` is good for `π_S` if `S = F\N`. (1)

**Part 1.** Let `N` be a facet with the largest number of elements. Choose `S ⊆ R` and `s in {0,1}^V` uniformly and independently, and take `(π_S, s)`. Let `F` be a facet and `σ in {0,1}^F`. With probability `2^{-|R|}` we have `S = F\N`, and then `F` is good by (1). With probability `2^{-|F|}`, independently, `s = σ` on `F`. And `|R| + |F| = d - |N| + |F| <= d`. ∎

**Part 2.** Put `V' = V\{a}` and `R' = V'\N`, so `|R'| = d-1-|N|`. Choose `S ⊆ R'` and `s in {0,1}^{V'}` uniformly and independently, and let `π` have `S` at the top, then `N`, then `R'\S`. Let `G` be as in the statement, and suppose `S = G\N`. Let `j in V'\G`. If `j in N`, the elements of `G` below `j` are in `N`, so the set in the statement is a subset of `N`. If `j in R'`, then `j in R'\S` is in the lowest block, which contains no element of `G`, and the set is `{j}`. So the event has probability at least `2^{-|R'|-|G|}`. As `G ∪ {a}` is a face, `|G| <= |N|-1`, and `|R'| + |G| <= d-2`. ∎

**Random bijections.** Let `N` be a facet. For each `z in {0,1}^N` choose a bijection `q_z` from the set of subsets of `R` to `{0,1}^R`, uniformly at random, independently for different `z`. For `s = (z,ρ)`, `z in {0,1}^N`, `ρ in {0,1}^R`, take the pair `(π_S, s)` with `S = q_z^{-1}(ρ)`. These are `2^d` pairs. We say that they *serve* `(F,σ)`, `F` a facet, `σ in {0,1}^F`, if one of them has `s = σ` on `F` and `F` good.

(2) *`(N,σ)` is always served:* take `z = σ` and `ρ = q_z(∅)`.

(3) *For a facet `F != N`, `(F,σ)` is not served with probability at most `exp(-2^{|N|-|F|})`.* Let `Y = F\N`. There are `2^{|N\F|}` vectors `z` with `z = σ` on `F ∩ N`. For each of them `q_z(Y)` is uniformly distributed in `{0,1}^R`, so `q_z(Y) = σ` on `Y` with probability `2^{-|Y|}`; in that case the pair of `s = (z,q_z(Y))` serves `(F,σ)`, by (1). These events are independent for different `z`. So the probability in question is at most `(1-2^{-|Y|})^{2^{|N\F|}} <= exp(-2^{|N\F|-|Y|})`, and `|N\F| - |F\N| = |N| - |F|`.

**Part 4.** The expected number of pairs `(F,σ)` that are not served is at most the sum in the statement, so it is less than `1`. So for some choice of the `q_z` all are served, and the `2^d` pairs form a scheme. By part 1 of the lemma, `I(K) <= 2^d`. For the special case: if there is a facet `F != N`, then `V` is not a facet, so `Σ_F 2^{|F|} < Σ_{F ⊆ V} 2^{|F|} = 3^d`, and each exponential is at most `exp(-d ln 3) = 3^{-d}`. If there is no such `F`, the sum is empty. ∎

**Part 3.** If `V in Δ`, then `K = [-1,1]^d` and `I(K) = 2^d`. Otherwise let `N` be a facet with the largest number of elements, and let `λ = ⌈d ln 3⌉`. Take `λ` independent copies of the random list above. By (3), and as `|N| >= |F|`, the probability that `(F,σ)`, `F != N`, is not served by any of them is at most `e^{-λ} <= 3^{-d}`. The number of pairs `(F,σ)` is less than `3^d`, as in part 4. So for some choice all are served, by a list of length `λ2^d`. ∎

**Part 5.** Zero sets of extreme points are the complements of facets. Let `F_i = V\Z_i`, and let `ω_i` be an order in which the elements of `Z_i` are above all others. Let `F` be a facet, `D = V\F`, and suppose `D ∩ Z_i = ∅`. Then `F` is good for `ω_i`: each `j in D` is below all elements of `Z_i`, so the set `{l in F : l below j} ∪ {j}` does not meet `Z_i`, and it is a subset of `F_i in Δ`.

To `s in {0,1}^V` attach the order `ω_i`, where `i in {0,...,p}` is the number of ones of `s` modulo `p+1`. Let `F` be a facet and `σ in {0,1}^F`. The vectors `s` with `s = σ` on `F` have `|D| >= p` free coordinates, so their numbers of ones take at least `p+1` consecutive values, and every `ω_i` occurs. One of them has `D ∩ Z_i = ∅`. So the `2^d` pairs form a scheme. For the special case: a set `D` with `p` elements cannot meet all of `p+1` pairwise disjoint sets. ∎

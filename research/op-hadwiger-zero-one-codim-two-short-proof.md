---
rg: 2
id: op-hadwiger-zero-one-codim-two-short-proof
kind: route
title: A second, short proof by induction: facets that contain the whole complement of N are served inside N by the scheme of a link
target: op-hadwiger-zero-one-codim-two
requires: [op-zero-one-bodies-scheme-lemma, op-illumination-equals-covering]
---
Notation as in [[op-zero-one-bodies-scheme-lemma]]. We show by induction on `|V|`: *a simplicial complex `Δ` on `V` that contains all `{i}` and a face with at least `|V|-2` elements has a scheme that consists of exactly one pair `(π^s,s)` for each `s in {0,1}^V`.* Its length is `2^{|V|}`. (The schemes in part 3 of the lemma have this form.) With part 1 of the lemma this gives `I(K) <= 2^d`, and the covering form follows from [[op-illumination-equals-covering]].

Let `N` be a facet with the largest number of elements and `R = V\N`. If `R = ∅`, all `s` with any order form a scheme. If `|R| = 1`, use parts 3 and 4 of the lemma, `|Y| = 1`. So let `|R| = 2`. For every facet `F`, `D = V\F` has at least two elements.

Let `𝒟` be the set of all `D = V\F`, `F` a facet, with `D ⊆ N`; these are the facets with `F\N = R`. In parts 3 and 4 of the lemma, take all `φ_i = 1` for the sets `Y` with one element. Only `Y = R` needs a choice.

(a) *All `D in 𝒟` have at least three elements* (or `𝒟` is empty). Then `|N\F| = |D| >= 2^2-1` if `F\N = R`, and parts 3 and 4 give a scheme.

(b) *Some `a in N` is in all `D in 𝒟`.* Let `φ_a` be one nonzero vector of `F_2^2` and `φ_i` another one for all `i in N`, `i != a`. Each `D in 𝒟` contains `a` and another element, so `{φ_i : i in D}` spans `F_2^2`, and parts 3 and 4 give a scheme.

(c) *Neither.* Let `Λ = {G ⊆ N : G ∪ R in Δ}`, a simplicial complex on `N`. Its facets are the sets `N\D`, `D in 𝒟`: if `G` is maximal in `Λ` and `F` is a facet of `Δ` containing `G ∪ R`, then `F ∩ N = G`. For each `i in N` some `D in 𝒟` does not contain `i`, so `{i} in Λ`. Some `D in 𝒟` has two elements, so `Λ` has a face with `|N|-2` elements. By induction `Λ` has a scheme consisting of one pair `(β_z,z)` for each `z in {0,1}^N`. Apply part 3 of the lemma to `N` with an arbitrary map `g_R`, and let the order inside the block `N` be `β_z` for `s = (z,ρ)`. The facets `F` with `F\N != R` satisfy (c) or are equal to `N`, so they are served. Let `F\N = R`, `D = V\F in 𝒟`, and `σ in {0,1}^F`. Let `ρ = σ` on `R`, and choose `z` with `z = σ` on `F ∩ N` and `N\D` good for `β_z` in `Λ`. Let `j in D`. The elements of `F` below `j` are in `R ∪ {i in N\D : i below j in β_z}`, and `{i in N\D : i below j in β_z} ∪ {j} in Λ`. So `{i in F : i below j} ∪ {j}` is a subset of a face of `Δ`. So `F` is good for the order of `s = (z,ρ)`, wherever the elements of `R` are. ∎

---
rg: 2
id: free-group-subgroups-with-equal-derived-subgroups-proof
kind: route
title: "Chains in Schreier graphs show that only finitely many subgroups share a derived subgroup, and then powers can be moved into the normalizer"
target: free-group-subgroups-with-equal-derived-subgroups
requires: []
---
This is the proof of A. Tursunbaev ([arXiv:2609.06755v2](https://arxiv.org/abs/2609.06755v2)), in our words. `[a, b] = a^-1 b^-1 a b`. Two theorems of M. Auslander and R. C. Lyndon (Amer. J. Math. 77 (1955), Theorems 1 and 3) are taken as known. Let `E` be a noncyclic free group.

- **(AL1)** If `N ≠ 1` is normal in `E`, `g` is in `E` and `[N, g] ≤ N'`, then `g` is in `N`.
- **(AL2)** If `N` and `M` are normal in `E` and `N' = M'`, then `N = M`.

## Finite index

**Lemma 1.** *Let `H` have finite index in the noncyclic free group `E`, and let `D = H'` be normal in `E`. Then `H` is normal in `E`.*

*Proof.* Let `C` be the intersection of all conjugates of `H`, `Ω = E/C` and `P = H/C`. `Ω` is finite. `D` is normal in `E` and lies in `H`, so `C' ≤ D ≤ C`. Let `V` be the tensor product of `C/C'` with the rational numbers `Q`, a right `QΩ`-module by conjugation, and let `W` be the subspace spanned by `D/C'`. It is a submodule, because `D` is normal in `E`.

Since `P` is finite, its rational homology vanishes in positive degrees. So `H_1(H; Q)` is the space of coinvariants `V/V I_P`, where `I_P` is the augmentation ideal of `QP`. The kernel of `C/C' → H/H'` is `D/C'`. Hence `W = V I_P`.

`V` has a direct summand isomorphic to `QΩ`. If `E` has finite rank `n ≥ 2`, the relation module sequence `0 → V → (QΩ)^n → I_Ω → 0` gives `V ≅ Q ⊕ (QΩ)^(n-1)`. If the rank is infinite, there is a free basis of `E` with an element `x` in `C`: finitely many basis elements generate `E` modulo `C`, and a further basis element can be multiplied by a word in these. In the relation module sequence the basis vector that belongs to `x` is mapped to `x̄ - 1 = 0`. So it spans a direct summand `QΩ` of `V`.

Project `V` onto this summand. The image of `W = V I_P` is `J = QΩ I_P`, and it is a right submodule of `QΩ`. As a left ideal `J` is spanned by all `ωp - ω` with `ω` in `Ω` and `p` in `P`, so `QΩ/J` has the left cosets `ωP` as a basis. For `p` in `P` and `ω` in `Ω` the element `(p - 1)ω` is in `J`. So `pωP = ωP`, that is, `ω^-1 p ω` is in `P`. Hence `P` is normal in `Ω`. ∎

## Chains in Schreier graphs

Let `X` be a free basis of a free group `E` and `H ≤ E`. The Schreier graph `Γ_H` has the cosets `Hg` as vertices and an edge from `Hg` to `Hgx` for every `x` in `X`. Let `w` be a word for an element of `H`. The path with label `w` that starts at `H` is closed. Let `σ_H(w)` be its chain: the sum of the edges that it runs through, with sign. This depends only on the element and gives a homomorphism from `H` to the free abelian group on the edges. `H` is the fundamental group of `Γ_H`, and a closed path in a graph is trivial in homology only if its chain is 0. So

**(1)** *the kernel of `σ_H` is `H'`.*

**Lemma 2.** *Let `D = H'` be normal in `E`, and let `c` be in `H` but not in `D`, such that `cD` is central in `E/D`. Then `H` has finite index in `E`.*

*Proof.* Let `g` be in `E`. Then `g c g^-1` is in `cD`, so it is in `H`. Therefore the path with label `c` that starts at the vertex `Hg` is closed. The path with label `g c g^-1` from `H` runs along `g`, then along this closed path, then back along `g`. So the chain of the closed path is `σ_H(g c g^-1) = σ_H(c)`, which is not 0. Fix an edge `e` with a nonzero coefficient in it. For every vertex the path with label `c` from this vertex runs through `e`. For each letter of the word `c` there is at most one starting vertex for which this letter runs through `e`. So the number of vertices is at most the length of the word. ∎

**Lemma 3.** *Let `H' = K' = D ≠ 1` for subgroups `H` and `K` of `F`. Then `H = K` or `H ∩ K = D`.*

*Proof.* Let `c` be in `H ∩ K` but not in `D`. `D` is normal in `E = ⟨H, K⟩`. The groups `H/D` and `K/D` are abelian, contain `cD` and generate `E/D`, so `cD` is central in `E/D`. By Lemma 2 `H` and `K` have finite index in `E`. By Lemma 1 both are normal in `E`. By (AL2) `H = K`. ∎

**Lemma 4.** *Let `D ≠ 1` be a subgroup of `F`. There are only finitely many subgroups `H` of `F` with `H' = D`.*

*Proof.* `D` is free and not trivial, so there is `d` in `D` that is not in `D'`. Take a word for `d`. Its path in `Γ_D` from the vertex `D` has a nonzero chain by (1). Let `Db_1, ..., Db_m` be the different vertices of this path, and let `T` be the set of all `b_i b_j^-1` with `i ≠ j`. `T` is finite and does not meet `D`.

Let `H' = D`. Then `D ≤ H`, and there is a map of graphs from `Γ_D` to `Γ_H` with `Dg ↦ Hg`. If `H` does not meet `T`, this map is injective on the vertices of the path, hence also on its edges, because an edge is given by its first vertex and its label. So `σ_H(d) ≠ 0`, and `d` is not in `H' = D` by (1), which is false. So `H` meets `T`.

By Lemma 3 the sets `H ∩ T` for different `H` with `H' = D` are disjoint, since their intersection lies in `D ∩ T`. They are not empty, so there are at most `|T|` such `H`. ∎

## Proof of the theorem

Let `D = H' = K' ≠ 1` and suppose `H ≠ K`. By Lemma 3 `H ∩ K = D`. Let `E` be the normalizer of `D` in `F`. It contains every subgroup `S` with `S' = D`, and it permutes these finitely many subgroups by conjugation. Let `L` be the kernel of this action and `m` its index in `E`. Then `g^m` is in `L` for all `g` in `E`.

`K/D` is a free abelian group and not trivial. Choose `k` in `K` but not in `D`, and let `q = k^m`. Then `q` is in `K ∩ L` and not in `D`.

Let `h` be in `H` and `p = h^m`, which is in `H ∩ L`. As `q` normalizes `H`, the commutator `[p, q]` is in `H`. As `p` normalizes `K`, it is in `K`. So `[h^m, q]` is in `D`. Hence conjugation by `q` induces an automorphism `α` of the free abelian group `H/D` with `m α(a) = m a` for all `a`, and so `α` is the identity. This says `[H, q] ≤ D = H'`.

`H` is a nontrivial normal subgroup of the noncyclic free group `⟨H, q⟩`. By (AL1) `q` is in `H`. So `q` is in `H ∩ K = D`, a contradiction. ∎

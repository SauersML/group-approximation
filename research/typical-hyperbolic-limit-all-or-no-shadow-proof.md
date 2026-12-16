---
rg: 2
id: typical-hyperbolic-limit-all-or-no-shadow-proof
kind: route
title: Having no quotient in P is an open condition, and Osin's theorem makes it dense
target: typical-hyperbolic-limit-all-or-no-shadow
requires:
  - olshanskii-g-subgroup-quotient-theorem
  - kazhdan-hyperbolic-group-with-no-sofic-quotient
---

The second prerequisite is used only for the corollary. Let `S_0 ⊂ S` be the dense set in the definition of `S`, and `Z` the set of `(G, a) ∈ 𝒢` such that `G` has no nontrivial homomorphism to a group in `P`.

**`Z` is open in `𝒢`.** Suppose `(G_n, a_n) → (G, a)` with `(G_n, a_n) ∉ Z`. Choose nontrivial homomorphisms `f_n` from `G_n` onto groups `H_n` in `P`. For infinitely many `n` the image of the same generator is nontrivial. By compactness, a subsequence of these marked groups `(H_n, f_n(a_n))` converges to a marked group `(H, b)`, in which that
generator is nontrivial. `H` is in `P`. A word that is trivial in `G` is trivial in `G_n` for large `n`, so in `H_n`, so in `H`. So `H` is a nontrivial quotient of `G`, and `(G, a) ∉ Z`.

**If (1) fails, `Z` meets `S_0`.** As `P` is closed under limits, some group `G` in `S_0` is not in `P`. Let `N` be the intersection of the kernels of the homomorphisms from `G` to groups in `P`. If `N = 1`, then `G` is a limit of its images in finite products of groups in `P`, so it would be in `P`. So `N ≠ 1`. `G` has no nontrivial finite
normal subgroup, so `N` is infinite. It is not virtually cyclic, since `G` would then preserve the limit set of `N`, which has two points, and be virtually cyclic. The largest finite subgroup `E(N)` normalized by `N` is unique, so `G` normalizes it, so `E(N) = 1`. By part 1 of the first prerequisite, `N` is a `G`-subgroup in Olshanskii's sense: there is
an epimorphism `f : G → T` onto a non-elementary hyperbolic group with `f(N) = T`. By part 2 it can be chosen with torsion-free kernel and bijective on conjugacy classes of elements of finite order, so `T` is torsion-free if `G` is. A homomorphism from `T` to a group in `P` kills `f(N) = T`. So `T` has no nontrivial homomorphism to a group in `P`. The same holds
for the quotient of `T` by its largest finite normal subgroup, which is non-elementary hyperbolic without nontrivial finite normal subgroups. So `Z` contains a point of `S_0`.

**Then `Z ∩ S` is dense in `S`.** By Theorem 2.9 of Osin's paper (https://arxiv.org/abs/2004.07479, numbered as in the arXiv source, label `hyp`), with the equivalence of (a) and (c) in Theorem 2.2 there, both spaces `S` have this property: for nonempty open `U, W ⊂ S` some finitely generated group has a marking in `U` and one in `W`. Apply it to `Z ∩ S` and any nonempty open
`W`. Since `Z` does not depend on the marking, `W` meets `Z`.

**The two cases exclude each other.** If (1) holds, no nontrivial group in `S` is in `Z`, and `S` contains nontrivial groups.

**Corollary.** The class of sofic groups has the closure properties. By the second prerequisite there is a nontrivial torsion-free hyperbolic group without nontrivial sofic quotient. It is not cyclic, so it is in both sets `S_0`, and it is not sofic. So (2) holds. Finite and amenable groups are sofic. For the last sentence: hyperlinear groups and MF groups have the
closure properties, so (1) holds for them exactly when all groups in `S_0` are hyperlinear, or MF.

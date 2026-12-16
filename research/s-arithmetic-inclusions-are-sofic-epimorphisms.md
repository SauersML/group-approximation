---
rg: 2
id: s-arithmetic-inclusions-are-sofic-epimorphisms
kind: claim
title: For a simply connected K-group G that contains SL_6, two homomorphisms from G(O_S), or from G(K), to a sofic group that agree on G(O) are equal (given Section 2 of Thom's preprint)
distinct_from:
  uniform-lifts-over-s-integers-avoid-the-primes-in-s: that is the lemma on lifts of root groups; this is the resulting rigidity theorem for all K-groups that contain SL_6.
  finite-by-sl6-s-integer-lattice-sofic-iff-rf: that is about soficity of extensions; this is about pairs of homomorphisms into an arbitrary sofic group, and holds for groups that are not split.
---

**Setting.** `K` is a number field with ring of integers `O`, and `S` a finite nonempty set of finite places. `G` is a connected, simply connected, absolutely almost simple linear algebraic group over `K`, with a fixed embedding in some `GL_N`, which defines `G(O)` and `G(O_S)`. We assume that there is a nontrivial homomorphism `phi : SL_6 -> G` over `K`. This holds if the `K`-rank of `G` is at least 6, and for `SL_n`, `n >= 6`.

**Statement** (given `thom-uniform-lifts-along-kazhdan-subgroups`, from an unrefereed preprint). Let `Gamma` be a subgroup of finite index in `G(O_S)`, and let `Gamma_0` be its intersection with `G(O)`.

1. Let `f_1, f_2 : Gamma -> Delta` be homomorphisms to a sofic group that agree on `Gamma_0`. Then `f_1 = f_2`.
2. For every subgroup `Gamma'_0` of finite index in `Gamma_0` there is a subgroup `H` of finite index in `Gamma`, containing `Gamma'_0`, such that any two homomorphisms from `Gamma` to a sofic group that agree on `Gamma'_0` agree on `H`.
3. Two homomorphisms from `G(K)` to a sofic group that agree on `G(O)` are equal.
4. (Local form, for `G = SL_n`, `n >= 6`.) For `j != k` let `P_jk(O)` be the group of matrices in `SL(n,O)` that fix the basis vector `e_j` and the dual basis vector `e_k^*`, and let `Q` be a subgroup of finite index in `P_jk(O)`. There is `m >= 1` such that any two homomorphisms from `SL(n,O_S)` to a sofic group that agree on `Q` agree on the root elements `1 + tE_jk`, `t in mO_S`.

**In words.** In the category of sofic groups the inclusions of `SL(n,Z)` in `SL(n,Z[1/p])` and in `SL(n,Q)` are epimorphisms for `n >= 6`, although they are far from surjective. For residually finite target groups this is strong approximation. In the category of all groups every epimorphism is surjective, so the statement fails for some target groups, for example for amalgams: see `s-arithmetic-doubles-and-actions-are-nonsofic`.

**Trust.** Only the facts (c) and (d) of `thom-uniform-lifts-along-kazhdan-subgroups` are used, on lifts and their uniqueness, from Section 2 of Thom, https://arxiv.org/abs/2612.24298 (15 December 2026, not refereed). They enter through the lemma `uniform-lifts-over-s-integers-avoid-the-primes-in-s`. Flexible stability is not used; we do not know whether `SL(n,Z[1/p])` has it. The other inputs are standard: property (T) of the block groups `P_jk` and `P_(ab;l)` over `O` and `O_S` (see `finite-by-sl6-s-integer-lattice-sofic-iff-rf`), finite index of the elementary subgroups, Margulis' normal subgroup theorem, strong approximation, the theorems of Tits and Platonov that proper open subgroups of `G(K_v)`, `v` finite and `G` simply connected, are compact, and Borel and Tits for the remark on the rank.

**What does not follow.** Nothing is said about groups that contain no `SL_6` over `K`, in particular about anisotropic groups, that is cocompact lattices, or about homomorphisms to hyperlinear groups. This is not a priority claim. Two web searches on 2026-12-16 found no earlier version.

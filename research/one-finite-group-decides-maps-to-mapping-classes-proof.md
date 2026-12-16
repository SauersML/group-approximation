---
rg: 2
id: one-finite-group-decides-maps-to-mapping-classes-proof
kind: route
title: A nontrivial map either survives in the finite quotient or lands in a residually p-group
target: one-finite-group-decides-maps-to-mapping-classes
requires:
  - finite-targets-die-after-boundedly-many-relators
---

**Theorem 1.1.** Let `φ : Q → H` be nontrivial. If the composition with `H → H/H_0` is trivial, then `φ(Q)` is a nontrivial subgroup of `H_0`. So it has a nontrivial finite `p`-group as a quotient, and this has the quotient `Z/p`. ∎

**Theorem 1.2.** Each group `H` in the list has a map to `GL_n(F_2)`: reduction modulo `2`, or the action on the first homology with coefficients in `F_2`, which has dimension `n`. Let `H_0` be its kernel. It has finite index and is residually a finite 2-group:

- for `GL_n(Z)`: the kernels of the reductions modulo `2^k` intersect in `1`, and the kernel of `GL_n(Z/2^k) → GL_n(Z/2)` is a 2-group;
- for `Aut(F_n)` and `Out(F_n)`: Paris, Theorem 1.4 with `p = 2`;
- for the mapping class group of a closed oriented surface `Σ` of genus `g`: it embeds in `Out(π_1 Σ)` by the theorem of Dehn, Nielsen and Baer if `g >= 1`, and the same Theorem 1.4 applies.

By part 1, a group `Q` with a nontrivial map to `H` has one to `GL_n(F_2)` or to `Z/2`. Since `n >= 2`, the group `GL_n(F_2)` contains an element of order 2, so in both cases `Q` has a nontrivial map to `GL_n(F_2)`. ∎

**Theorem 1.3.** Suppose `Q` acts nontrivially. Let `k` be the largest level such that `Q` fixes all vertices up to level `k`. Then `Q` fixes some vertex `v` of level `k` and permutes its children nontrivially. This is a nontrivial map to `Sym(m)` with `m <= n`, and `Sym(m)` embeds in `Sym(n)`. ∎

**Theorem 2.1 and 2.2.** By Theorem 1 it is enough to bound the probability of a nontrivial map to `GL_n(F_2)`, of order at most `2^(n^2)`, or to `Sym(n)`, of order at most `n^n`. This is Theorem 3 of the prerequisite.

**Theorem 2.3.** Let `K = ⌊q^(dl)⌋`. For `n = 2g` or `n` below a constant times `q^((d/2-ε) l)` we have `n^2 = O(q^((d-2ε) l))`, so the bound in 2.1 tends to `0`; maps for smaller `n >= 2` are covered because the bound increases with `n`, and there are at most `q^l` values of `n`. For `n = 1`, `Out(Z) = Z/2`, and for genus `0` the group is trivial; `Z/2` embeds in `GL_2(F_2)`.

For a locally finite tree with all valences at most `n`: random groups at every positive density have property (FA) with probability tending to `1` (Dahmani, Guirardel and Przytycki, https://arxiv.org/abs/0904.3854, Theorem 1.5, for the same model). So `Q` fixes a vertex (after subdivision, if edges are inverted; the subdivided tree has valences at most `n` too, as `n >= 2`). With this vertex as root each vertex has at most `n` children, and 2.2 applies: `n log n = O(l q^((d-ε) l))` is small compared with `K`. ∎

**Remarks in the claim.** A finitely generated subgroup of `GL_n` of a field lies in `GL_n(A)` for a finitely generated domain `A`. Let `m` be a maximal ideal of `A`. Then `A/m` is a finite field, of characteristic `p` say, the kernel of `GL_n(A/m^k) → GL_n(A/m)` is a finite `p`-group, and the powers of `m` intersect in `0` by Krull's theorem. So the group is virtually residually `p`. For Higman's group: at densities below `1/2` the random group is infinite and embeds in it; above `1/2` the random group is trivial. ∎

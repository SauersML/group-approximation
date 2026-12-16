---
rg: 2
id: brin-2v-maps-trivially-to-almost-tree-automorphisms
kind: claim
title: "Every homomorphism from Brin's group 2V to a group of almost automorphisms of a regular tree is trivial, so 2V embeds in no Röver–Nekrashevych group of a group of tree automorphisms"
distinct_from:
  brin-thompson-2v-embeds-in-no-zipper-group: that concerns groups with a zipper action, through distortion, and is open there; an almost automorphism group is not of that kind in general, and the argument here uses no distortion.
  brin-thompson-nv-fibre-elements-are-cubically-elliptic: that shows fibre elements elliptic in every commensurating action of nV; this uses the same central element in a target where finitely generated groups of elliptic elements are residually finite, and so gets a statement about homomorphisms.
  kazhdan-subgroups-of-rover-nekrashevych-groups-are-rf: applied to G = Aut(X*), that gives the corollary for 2V from `brin-2v-has-kazhdan-t`; this is a direct argument that treats every C(C,Gamma) x| V.
  higman-group-embeds-in-no-almost-automorphism-group: that is the same conclusion for Higman's four-generator group, by a different argument.
---

**Setting.** Let `X` be a finite set with `d >= 2` elements and `r >= 1`. The *almost automorphism group* `A_(d,r)` consists of the homeomorphisms of `r` disjoint copies of `X^omega` that are given piecewise, on finitely many
cones, by `u w -> v k(w)` with `k` an automorphism of the rooted tree `X*`. It contains the Higman–Thompson groups, all Röver–Nekrashevych groups `V_(d,r)(G)` with `G <= Aut(X*)` self-similar, and, for `r = 2`, the automorphism group of the unrooted
`(d+1)`-regular tree. These groups are also called Neretin groups.

Let `C = {0,1}^omega`, let `V` be Thompson's group acting on `C`, and for a group `Gamma` let `L(Gamma) = C(C, Gamma) x| V`, where `C(C, Gamma)` is the group of locally constant functions and `(vf)(x) = f(v^(-1) x)`. The constant
functions form a copy of `Gamma` that commutes with `V`. The group `L(Gamma)` is known as the labeled Thompson group `V(Gamma)`; see X. Wu, Z. Wu, M. Zhao and Z. Zhou, arXiv:2407.07703, who trace it back to Thompson.

**Theorem.** Let `Gamma` be a finitely generated group and `phi: L(Gamma) -> A_(d,r)` a homomorphism.

1. The image under `phi` of the constant functions is residually finite. It has a subgroup of finite index that embeds in a finite power of `Aut(X*)`, and in a finite power of `G` if the image of `phi` lies in `V_(d,r)(G)`.
2. If `Gamma` has no nontrivial finite quotient, then `phi` is trivial on all of `C(C, Gamma)`.
3. `L(Gamma)` embeds in some group `A_(d,r)` if and only if `Gamma` embeds in `Aut(Y*)` for some finite set `Y`. The "if" part holds for every `Gamma`, finitely generated or not.

**Corollary.** For `n >= 2` every homomorphism from Brin's group `nV` to `A_(d,r)` is trivial, for all `d` and `r`. In particular `2V` embeds in no Röver–Nekrashevych group
`V_d(G)`, whatever the self-similar group `G <= Aut(X*)` is.

`V` itself embeds in every `A_(d,r)`. For `d = 2` this is clear. For `d >= 3` the proof of part 3 with trivial `Gamma` gives an embedding in `A_(d,d-1)`, and all `A_(d,r)` with the same `d` embed in each other. So the corollary separates one-dimensional from higher-dimensional Thompson groups, and the reason is the subgroup `L(V)` of `2V`: `V` acting on one coordinate, with a second copy of `V` that may
depend on that coordinate.

**`G` has to act faithfully.** A similar group can be attached to any homomorphism `G -> G wr Sym(d)` (arXiv:2407.07703, Definition 1.8, for `d = 2`). For `g -> (g,g)` that group is `L(G)` itself, and for `G = 2V` it contains `2V`. The corollary is about groups of
homeomorphisms.

**What is used from the literature.** A finitely generated subgroup of `A_(d,r)` without elements that contract a cone into itself permutes a finite partition into cones. This is due to Le Boudec and Wesolek (*Commensurated subgroups in
tree almost automorphism groups*, arXiv:1604.04162v3, Theorem 1.4 and Corollary 3.6; for `d, r >= 2`). The proof page contains a short direct proof of the part that is needed; it follows `almost-automorphism-torsion-subgroups-are-rf-proof`, where the same argument is
written for torsion groups. Simplicity of `nV` is due to Brin (`brin-groups-nv-are-fp-and-simple`).

**Relation to soficity.** The theorem `amenable-self-similar-rn-groups-are-sofic` makes `V_d(G)` sofic for amenable `G`, while `2V` is not sofic if the proposed proof `brin-2v-nonsofic-research-proof` is right. The corollary shows that these two
statements cannot collide through an embedding of `2V`, and that no proof of non-soficity for a group `V_d(G)` can go through a copy of `2V` in it.

Literature checked 2026-12-15 (four web searches, two of them by the referee, excerpts only, and the source of arXiv:1604.04162): neither the corollary nor part 3 was found stated.

## Attempts

- *Translation numbers (2026-12-15, replaced).* A first sketch counted how many cone markings `u -> pu` an element moves, took the growth rate `tau` along powers, and compared commuting copies of `V` over disjoint clopen sets by an averaging inequality, to get
  `tau = 0` on the fibre copy of `V`. It was never checked in full. The central element `1_C` of `P` gives the same vanishing in a few lines, so nothing needs to be revived.

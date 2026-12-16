---
rg: 2
id: coset-wreaths-embed-with-fg-amenable-kernel
kind: claim
title: If Q acts on a finitely generated amenable group with a point of trivial stabilizer, every wreath product Z/p wr_(Q/Gamma) Q embeds in a split extension of Q by a finitely generated amenable group
distinct_from:
  fg-rf-kernel-split-extensions-preserve-soficity: "That says that a finitely generated residually finite kernel is harmless; the kernels here are finitely generated and amenable but in general not residually finite."
  fg-solvable-kernel-split-extension-nonhyperlinear: "That is the application to one family of pairs; this is the general embedding."
---
Let `Q` be a countable group acting by automorphisms on a finitely generated amenable group `M`. Let `Gamma` be a subgroup of `Q`, and suppose
that some point of `M` has its stabilizer in `Q` contained in `Gamma`. Let `p` be a prime. Then there are a finitely generated amenable group `N`, an action
of `Q` on `N` by automorphisms, and a `Q`-equivariant embedding of the direct sum of copies of `Z/p` indexed by `Q/Gamma` into the center of `N`.

So the split extension `N x| Q` contains the wreath product `Z/p wr_(Q/Gamma) Q`. If `M` is solvable of derived length `l`, then `N` is solvable of
derived length at most `l + 2`. If `Q` is finitely generated, so is `N x| Q`.

**Linear groups.** Every finitely generated subgroup `Q` of `GL_r(F)`, `F` a field, acts on a finitely generated metabelian group with a point of trivial
stabilizer. So for such `Q` the conclusion holds for every subgroup `Gamma`, with `N` solvable of derived length at most 4.

**Idea.** P. Hall's upper triangular matrix groups have a large center in which any subgroup may be divided out. (He used this to show that every nontrivial
countable abelian group is the center of a 2-generator center-by-metabelian group: *Finiteness conditions for soluble groups*, Proc. London Math. Soc. (3) 4
(1954), 419--436, Theorem 6, read as quoted in arXiv:1206.2072, Appendix A.) Over the group ring of `M` the center is the
group ring itself, so `Q` permutes a basis of it, and one orbit can be folded onto `Q/Gamma`.

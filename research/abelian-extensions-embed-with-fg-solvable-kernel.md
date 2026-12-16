---
rg: 2
id: abelian-extensions-embed-with-fg-solvable-kernel
kind: claim
title: Every countable extension of a group Q of integer matrices by an abelian group embeds in a split extension of Q by a finitely generated solvable group of derived length at most 3
distinct_from:
  coset-wreaths-embed-with-fg-amenable-kernel: "That embeds the wreath products Z/p wr_(Q/Gamma) Q; this embeds every extension of Q by a countable abelian group, split or not, and gives derived length 3 for groups of integer matrices."
  ce-covariant-models-force-solvable-kernel-closure: "Its item 1 passes from arbitrary extensions with abelian kernel to split ones; this goes on to split extensions with a finitely generated kernel."
  fg-rf-kernel-split-extensions-preserve-soficity: "That is the positive theorem for finitely generated residually finite kernels; this shows how much is lost for finitely generated kernels that are not residually finite."
---
**Statement.** Let `Q` be a countable group that acts by automorphisms on a finitely generated group `M`, and suppose that some point of `M` has trivial stabilizer in `Q`. Let `E` be a group with an abelian normal subgroup `A` such that `E` is countable and `E/A` is isomorphic to `Q`.
Then there are a finitely generated group `N` and an action of `Q` on `N` by automorphisms such that `E` embeds in the semidirect product `N x| Q`, compatibly with the maps onto `Q`. Moreover:

1. `N` has a central subgroup `C`, invariant under `Q`, that contains the image of `A`, and `N/C` is the semidirect product of an abelian group with `M x Z`.
2. If `M` is amenable, so is `N`. If `M` is solvable of derived length `l >= 1`, then `N` is solvable of derived length at most `l + 2`.
3. If `Q` is finitely generated, so is `N x| Q`.

**Two cases.**

- If `Q` is isomorphic to a subgroup of `GL_n(Z)` for some `n`, one can take `M` free abelian of rank `n^2`. Then `N` is center-by-metabelian, so its derived length is at most 3.
- If `Q` is a finitely generated linear group over a field, one can take `M` metabelian. Then the derived length of `N` is at most 4.

**What it means for permanence questions.** Let `P` be a property of groups that passes to subgroups, such as soficity or hyperlinearity. Suppose that for a given `Q` in `GL_n(Z)` every split extension of `Q` by a finitely generated solvable group of derived length at most 3 has `P`. Then every extension of `Q` by a
countable abelian group has `P`, central extensions included. So for such `Q`, split extensions with a finitely generated solvable kernel of derived length at most 3 are at least as hard as all extensions with a countable abelian kernel, finitely generated or not. For derived length at most 2 the kernel is residually finite by a theorem of P. Hall, and soficity and
hyperlinearity of `Q` pass to the extension (`fg-rf-kernel-split-extensions-preserve-soficity`). An application is
`dl-three-kernels-over-sp2gz-contain-deligne`.

**Credit.** For `Q = 1` the embedding is contained in a theorem of P. Hall: every nontrivial countable abelian group is the center of a 2-generator center-by-metabelian group (*Finiteness conditions for soluble groups*, Proc. London Math. Soc. (3) 4 (1954), 419--436, Theorem 6, read as quoted in arXiv:1206.2072, Appendix A). The proof here
is his matrix construction, made equivariant, together with the embedding of Kaloujnine and Krasner. A short search on 2026-12-15 found no source for the equivariant statement. This is not a priority claim.

---
rg: 2
id: deficiency-one-groups-with-sigma-are-ascending-hnn
kind: claim
title: "A deficiency one group that satisfies the Atiyah conjecture is an ascending HNN extension of a free group as soon as its Sigma invariant is not empty (Fisher and Linton)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Sam P. Fisher and Marco Linton, [*On the Novikov cohomology of HNN extensions*](https://arxiv.org/abs/2611.37821), arXiv 2611.37821v1, 27 November 2026, Theorem 1.1 and Corollaries 1.5 and 4.5.

**Statement.** 1. Let `G` be a finitely presented group of deficiency one that satisfies the strong Atiyah conjecture over `Q`, and let `φ` be a nontrivial homomorphism from `G` to `Z`. Then `φ` lies in the Bieri–Neumann–Strebel invariant `Σ^1(G)` if and only if `G` is an ascending HNN extension of a finitely generated free group with `φ` as its height map, that is, `φ` is zero on the base group and positive on the stable letter.
2. Let `G` be a torsion-free one-relator group and `φ` a nontrivial homomorphism from `G` to `Z`. Then `G` is an ascending HNN extension of a free group with height map `φ` if and only if the second cohomology of `G` with coefficients in the Novikov ring of `QG` for `φ` vanishes.
3. Let `R` be a commutative ring, `G` a group of type `FP(R)` and `φ` a nonzero homomorphism from `G` to the real numbers. If the top-dimensional cohomology of `G` with coefficients in the Novikov ring of `φ` vanishes, then the kernel of `φ` has smaller homological dimension over `R` than `G`.

**The question it answers.** Part 1 confirms a conjecture of Bieri for groups that satisfy the Atiyah conjecture. Part 2 generalizes a theorem of Brown on one-relator groups with two generators.

**What it gives us.** A cohomological test for being an ascending HNN extension of a free group that works for torsion-free one-relator groups with any number of generators. An ascending HNN extension of a free group is an extension of a locally free group by `Z`, so it is sofic. For one-relator groups soficity is known in general from another preprint (`one-relator-groups-sofic`); for groups of deficiency one as in part 1 this gives soficity whenever `Σ^1(G)` contains a nontrivial homomorphism to `Z`.

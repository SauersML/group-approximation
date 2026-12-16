---
rg: 2
id: fp2-groups-acting-on-dendrites-split
kind: claim
title: A torsion-free FP_2 group with a minimal convergence action on a dendrite splits over a trivial or infinite cyclic subgroup
---

Let `G` be a finitely generated torsion-free group of type `FP_2` over `F_2`. Suppose that `G` acts as a convergence group on a dendrite `D` with more than
one point, and that every orbit is dense. Then `G` is a nontrivial amalgamated product or HNN extension over a subgroup that is
trivial or infinite cyclic.

**Words used.** A dendrite is a compact, connected, locally connected metric space in which any two points are joined by exactly one arc. `G` acts as a
convergence group if every sequence of distinct elements has a subsequence `g_i` and points `a`, `b` with `g_i -> b` uniformly on compact subsets
of `D` minus `a`. For a finitely generated group `G = F/N` with `F` free of finite rank, `FP_2` over `F_2` means that
the abelianization of `N`, taken mod 2, is a finitely generated `F_2 G`-module. Finitely presented groups have this property.

**What it is for.** For finitely presented groups this follows from Stallings' theorem on ends and Bowditch, *Connectedness properties of limit sets*, Trans. Amer. Math. Soc. 351
(1999), Lemma 1.4. OpenAI's *The Singer conjecture in dimension four* cites that lemma, and it is the only step there that
needs a finite presentation and not just `FP_2`. So the statement here removes finite presentation from the theorem on first L2-Betti numbers,
see `pdn-groups-have-zero-first-l2-betti-number`.

**How it is proved** (`fp2-groups-acting-on-dendrites-split-proof`). Bowditch's proof turns the dendrite into an `R`-tree with an isometric action (Levitt)
and then applies the theorem of Bestvina and Feighn. Both use a finite presentation. In the first step it is needed only to know
that the leaves of a foliated 2-complex separate it, and for that a mod 2 homology condition is enough. In the second step arc
stabilizers are trivial, because `G` is torsion-free, and then Sela's theorem holds for all finitely generated groups.

**Status.** We found no earlier statement of this form with `FP_2` (two web searches on 2026-12-16, read in excerpts only). Dasgupta and Hruska (arXiv:2204.02463v2,
Proposition 9.2) weaken finite presentation in Levitt's theorem in another direction, to a finite presentation relative to finitely generated subgroups.

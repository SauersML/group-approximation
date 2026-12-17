---
rg: 2
id: thin-subgroups-of-sl3z-and-coherence
kind: claim
title: "In a Zariski-dense subgroup of infinite index in SL(3,Z) every unipotent subgroup is cyclic and every solvable subgroup is virtually abelian of rank at most 2; a finitely generated subgroup of SL(3,Z) that is not finitely presented must be of this kind"
---

A group is *coherent* if all its finitely generated subgroups are finitely presented. Serre asked whether `SL(3,Z)` is coherent (Problem F14 in Wall's list of 1979). This is open: see S. Douba, arXiv:2304.12638, and arXiv:2504.01494. For `n ≥ 4` the group `SL(n,Z)` is not coherent, because it contains `F₂ × F₂`.

A subgroup of `SL(3,Z)` is called *thin* here if it is Zariski-dense in `SL(3)` and has infinite index.

**Theorem 1.** Let `Δ` be a thin subgroup of `SL(3,Z)`.

1. Every unipotent subgroup of `Δ` is trivial or infinite cyclic.
2. Every solvable subgroup of `Δ` is finite, virtually `Z` or virtually `Z²`. If it is virtually `Z²`, a subgroup of finite index is isomorphic to a subgroup of finite index in the unit group of a totally real cubic field, and the nontrivial elements of this subgroup have three different real eigenvalues.
3. The centralizer in `Δ` of an element of infinite order is virtually `Z` or virtually `Z²`.
4. Every other subgroup of `Δ` contains a free group of rank 2.
5. For every proper parabolic subgroup `P` of `SL(3)` defined over `Q`, the group `Δ ∩ P` is virtually free.

**Theorem 2.** Let `Δ ≤ SL(3,Z)` be finitely generated and not finitely presented. Then `Δ` is thin, so Theorem 1 applies to it, and it preserves no nonempty properly convex open subset of the real projective plane. If there is such a `Δ`, there is also one that is torsion-free and one-ended.

**Theorem 3.** `SL(3,Z)` contains no subgroup `F₂ × Z`.

Route: `thin-subgroups-of-sl3z-and-coherence-proof`.

## What it means for Serre's question

The usual proof of incoherence finds `F₂ × F₂`. By Theorem 3 not even `F₂ × Z` occurs in `SL(3,Z)`. Two other mechanisms remain. Both reduce the question to one exact statement.

**Criterion A (amalgams).** *Let a group act on a set, and let `A, B` be finitely generated subgroups such that `C = A ∩ B` is not finitely generated. Suppose there are disjoint nonempty sets `X, Y` with `(A∖C)X ⊆ Y` and `(B∖C)Y ⊆ X`. Then `⟨A,B⟩ = A *_C B`, and this group is finitely generated and not finitely presented.*

Finitely generated subgroups of `SL(3,Z)` with an intersection that is not finitely generated do exist (S. Ye and Q. Zhang, arXiv:2605.25080). In their examples `A` and `B` lie in one maximal parabolic subgroup. By Theorem 2 such a pair never satisfies the criterion, since `⟨A,B⟩` is not thin. *Missing:* a pair with `⟨A,B⟩` thin, and sets `X, Y`, for example in the flag variety.

**Criterion B (fibring).** *Let `Λ` be a finitely presented group of rational cohomological dimension 2 that is virtually RFRS, with first `L²`-Betti number 0 and Euler characteristic different from 0. Then `Λ` is not coherent.* This follows from D. Kielak's theorem on fibring; Long and Reid had a similar criterion in 2011. *Missing:* such a subgroup of `SL(3,Z)`. It would have to be a thin subgroup of a kind that nobody has constructed; see Attempts.

## Attempts

**Broken: Criterion B with subgroups whose geometry is under control.** Groups of dimension 2 with positive Euler characteristic and first `L²`-Betti number 0 that are virtually RFRS exist; the simplest is `F₂ × F₂`, which Theorem 3 excludes here. The road breaks at the embedding into `SL(3,R)`, for these three classes of finitely generated discrete subgroups:

- subgroups that preserve a properly convex open set are virtually free or virtually surface groups (Theorem 2 and its proof);
- Anosov subgroups of `SL(3,R)` that are torsion-free are free or surface groups (R. Canary and K. Tsouvalas, arXiv:1904.02002, Theorem 1.1);
- relatively Anosov subgroups are virtually free or virtually surface groups (K. Tsouvalas and F. Zhu, arXiv:2401.03050, Theorem 1.1).

Free groups and surface groups with nonzero Euler characteristic have a first `L²`-Betti number different from 0, and all their finitely generated subgroups are finitely presented. So no group of these three classes satisfies Criterion B, and none is a witness to incoherence.

Not every known discrete subgroup of `SL(3,R)` is in one of these classes. The problem list named below mentions discrete groups `Z² * Z` in `SL(3,R)`, in which `Z²` contains singular elements. They do not help here: their first `L²`-Betti number is 1, and they are coherent. Whether `Z² * Z` occurs in `SL(3,Z)` is open.

*What is needed instead.* All finitely generated thin subgroups of `SL(3,Z)` known when the problem list of the workshop *Discrete subgroups of Lie groups* was written are virtually free or virtually surface groups, and to construct others is Problem 4.1 there. A group as in Criterion B would solve that problem, so this road is at least as hard. It needs a discrete subgroup that is not relatively Anosov, and a proof of discreteness and of its dimension that does not use Anosov methods. Inside `SL(3,Z)` discreteness is free, but then one must show that the index is infinite.

*A family to look at.* Long and Reid study representations `ρ_k` of the group of the figure-eight knot into `SL(3,Z)`. The image of the fibre group is a finitely generated normal subgroup of the image. They prove that the image has finite index for `k = 0, 2, 3, 4, 5` and leave `k ≥ 6` open.

## What is ours and what is not

Much of this is known, and the page mainly collects it in one place.

- *Theorem 1, part 1* is essentially in print. S. Dey and S. Hurtado (arXiv:2405.10209, proof of Proposition 5.7) list the unipotent subgroups `Z²` and note that a Zariski-dense subgroup of `SL(3,Z)` containing one is a lattice, by T. N. Venkataramana (1987).
- *Theorem 3 and the centralizers* are essentially in D. D. Long and A. W. Reid, *Small subgroups of SL(3,Z)*, 2011, Theorem 6.1 and its proof. They show that the groups of Seifert fibered spaces with geometry `H² × R` do not embed in `SL(3,Z)`.
- *Criterion B* is close to Proposition 5.2 of the same paper: if a subgroup of `SL(3,Z)` of virtual cohomological dimension 2 has a finitely generated normal subgroup of infinite index that is not free, then `SL(3,Z)` is not coherent.
- That a witness must be Zariski-dense is surely known to specialists. Criterion A combines ping-pong with an argument of G. Baumslag.

For parts 2, 4 and 5 of Theorem 1, for the reduction to one-ended groups and for the use of Criterion A here we found no source. They are short consequences of the above. Searched on 16 December 2026: seven web searches (mostly excerpts), passages of the two papers just named, and of arXiv:2304.12638, 2308.07785 and 1511.05767.

## The next questions

- Can a thin subgroup of `SL(3,Z)` contain `Z²` at all? Whether `Z² * Z` embeds in `SL(3,Z)` is a question of M. Kapovich (see arXiv:2405.10209).
- Does every thin subgroup have virtual cohomological dimension at most 2? `SL(3,Z)` has dimension 3, and so has its subgroup of unipotent triangular matrices. By part 5 of Theorem 1 the stabilizers in a torsion-free thin subgroup of the vertices and edges of the rational Tits building have dimension at most 1, so no such group sits at infinity. This does not yet answer the question. If the answer is yes, and if its second `L²`-Betti number vanishes, the methods of A. Jaikin-Zapirain and M. Linton point towards coherence; if that number is not 0, Criterion B points towards incoherence.

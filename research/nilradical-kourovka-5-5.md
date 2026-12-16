---
rg: 2
id: nilradical-kourovka-5-5
kind: claim
title: Some finitely generated abelian-by-polycyclic group acts faithfully on no finitely generated metabelian group (Kourovka 5.5, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-5-5/),
[Lean theorem `K55.wehrfritz`](https://github.com/alunik/kourovka-lean/blob/cddd1590dcb0baae8061bdd512e913a94aab054f/Kourovka/Problem55/K55.lean#L18),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/164b795ca63cd80551f366f3241d5007f036fe4d/docs/walkthroughs/5.5.md).
Their record gives credit for earlier work to B. A. F. Wehrfritz (the semilinear comparison and earlier embeddings), R. Strebel and J. R. J. Groves (the Heisenberg module with the three-term relation).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

There is a finitely generated group `G` with an abelian normal subgroup `A` and polycyclic quotient `G/A` such that for every finitely generated metabelian group `M` no homomorphism `G → Aut(M)` is injective.

**In the written sketch only:** `G = A ⋊ (H ⋊ Z)`, where `H` is the integral Heisenberg group, `Z` acts on it by the matrix with rows (2 1) and (1 1), and the centre of `H` acts on `A` by multiplication by 2.

## The question

Kourovka Notebook 5.5 (arXiv:1401.0300v52), B. A. F. Wehrfritz, 1976: is every finitely generated abelian-by-polycyclic-by-finite group isomorphic to a subgroup of `Aut(M)` for some finitely generated metabelian `M`? "If so, many of the tricky properties of `G` like its residual finiteness would become transparent." **Answer: no,** as printed.

## The idea

`H` acts on functions by `Xf(t) = t f(t)` and `Yf(t) = (1-t) f(2t)`. The constant function 1 satisfies `v = Xv + Yv`. The extra letter moves this relation through infinitely many directions of `Z^2`. If `G` acted on `M`, these relations would hold in a finite-dimensional space over a field on which `X` and `Y` act as semilinear maps. Orders at 0 and at infinity turn each relation into a condition that a rational vector lies on one of three rays. The matrix has irrational eigenlines, so a nonzero vector meets a given line at most once. So all shifts vanish, the maps become linear, and `[Y,X] = 2` contradicts the determinant.

## What it means for us

- **More than asked:** the quotient `G/A` is polycyclic, finite extensions are not needed.
- **Our pages:** `q-difference-lamplighter-is-not-quasi-linear` says: if a commutator acts on a torsion-free abelian normal subgroup as multiplication by `m`, `|m| ≥ 2`, then the group is not linear over any finite product of fields. In the written construction `[Y,X]` acts on `A` as 2, so the lemma applies to this `G` (our remark). The new result is stronger: `G` does not even act faithfully on a finitely generated metabelian group. `G` is still residually finite, like all finitely generated abelian-by-polycyclic groups (Jategaonkar, Roseblade). So it is a finitely generated residually finite soluble group that is linear over no finite product of fields and acts faithfully on no finitely generated metabelian group.
- **Next question:** none that we would take up. The word problem of `G` is solvable, so `G` embeds in a finitely presented simple group (`boone-higman-conjecture`, proved by OpenAI, 23 September 2026). Why it is solvable (our remark): `G` is residually finite, and it is given by finitely many relations (the group ring of `G/A` is Noetherian, P. Hall) together with the rule that all conjugates of finitely many generators of the normal subgroup `A` commute. For a map to a given finite group all this is a finite check. So one can list the words that are 1 in `G` and the words that are not.

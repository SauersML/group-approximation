---
rg: 2
id: spectral-isometries-of-cstar-algebras-are-jordan
kind: claim
title: "A linear map from one unital C*-algebra onto another that keeps 1 and all spectral radii is a Jordan isomorphism (Colbrook and Stepaniants, Lean proof registered)"
---
**Source.** M. J. Colbrook and G. Stepaniants, *A proof of the spectral isometry conjecture for C\*-algebras*, registered on 28 October 2026 as [PALOMAR-2026-10-28-000031](https://palomar-registry.org/entry?id=PALOMAR-2026-10-28-000031&version=1). Lean: [`Challenge.lean`](https://github.com/MColbrook/Proof-of-the-spectral-isometry-conjecture-for-C-star-algebras/blob/e08ba6700e58aff2ba00565b83ee24b71b226ed8/Challenge.lean).

**Status.** Reported, with a Lean proof. The manuscript behind it, *Spectral isometries of unital C\*-algebras*, is called unpublished in the entry's files and is not in the repository. The authors say that AI was used for the Lean formalization, its verification and review, and not to write the manuscript. The registry records that its own run accepted the Lean proof, with two proof checkers; the only reviewer it names is an AI model, with the outcome "neutral".

**What we checked** (16 December 2026). We read the three Lean statements with their definitions, the README, the notes on AI and the registry entry. We have not seen the manuscript, did not run Lean and did not check the proof.

## Statement

`A` and `B` are complex unital C*-algebras. The *spectral radius* of an element is the largest absolute value of a number in its spectrum. A linear map *preserves spectral radii* if every `a` and its image have the same one.

1. Let `T: A → B` be complex-linear and surjective with `T(1) = 1`, and let `T` preserve spectral radii. Then `T` is bijective and `T(a^2) = T(a)^2` for all `a`. It is not assumed that `T` is bounded or respects adjoints.
2. Without the assumption `T(1) = 1`: the element `T(1)` is a unitary in the centre of `B`, and `T(a) = T(1) J(a)` for a linear bijection `J` with `J(1) = 1` and `J(a^2) = J(a)^2`.
3. Let `δ` be a bounded linear map from `A` to itself such that `exp(zδ)` fixes `1` and preserves spectral radii for every complex `z`. Then `δ(ab) = δ(a)b + aδ(b)` for all `a`, `b`, and every `exp(zδ)` is bijective and multiplicative.

By the source, 1 is the spectral isometry conjecture: Conjecture 4.6 of M. Mathieu and G. J. Schick, *First results on spectrally bounded operators*, Studia Math. 152 (2002) ([doi](https://doi.org/10.4064/sm152-2-6)), and Problem 5 of M. Mathieu, *A collection of problems on spectrally bounded operators* (2009) ([doi](https://doi.org/10.1142/S1793557109000418)). We did not read these two papers. The source also notes that such a `T` need not respect adjoints, for example `T(a) = s a s^-1` for a suitable invertible `s`.

## What it gives us

The linear structure, the unit and the spectral radii of a unital C*-algebra determine its squares, and so the product `ab + ba`. They cannot determine the order of multiplication: the identity map from an algebra to its opposite preserves all three. We know of no open claim in this graph that depends on this.

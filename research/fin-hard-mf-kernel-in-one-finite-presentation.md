---
rg: 2
id: fin-hard-mf-kernel-in-one-finite-presentation
kind: claim
title: "Some finitely presented group has a normal subgroup N inside its MF radical, with MF quotient, and computable words that lie in N exactly for finite computably enumerable sets"
distinct_from:
  fixed-mf-radical-membership-is-sigma2-complete: "That is the consequence about the MF radical. This is the construction that its route needs."
  mf-safe-finite-presentation-compiler: "That gives a finitely presented group for each computably enumerable set. This asks for one group for all of them."
---

**OPEN.** This is the missing step in the route `fixed-mf-radical-sigma2-completeness-via-universal-quotient`, made a claim of its own on 2026-12-16.

**Exact statement.** Let `W_e` be the computably enumerable set with index `e`. There are a finitely presented group `U`, a normal subgroup `N` of `U` and a computable map from indices `e` to words `w_e` in the generators of `U` such that

1. every homomorphism from `U` to an MF group kills `N`;
2. `U/N` is MF;
3. `w_e` lies in `N` if and only if `W_e` is finite.

**What it would give.** The MF radical of `U` is then `N`, and membership in it is `Sigma^0_2`-complete (`fixed-mf-radical-membership-is-sigma2-complete`). It would also follow that no algorithm lists the laws of finiteness of kind MF, one of the three cases of `laws-of-finiteness-cannot-be-listed`: if `R` is the list of relations of `U`, the pair `(R, w_e)` is such a law exactly when `W_e` is finite.

**Known.** For each single `e` there is a finitely presented group that is MF if `W_e` is infinite and contains a fixed non-MF group if `W_e` is finite (`mf-safe-finite-presentation-compiler`). One fixed finitely presented group has an undecidable MF radical (`fixed-non-mf-radical-membership-undecidable`).

**Where the difficulty is.** The words with `W_e` infinite must survive in an MF quotient of the same group in which the words with `W_e` finite are invisible.

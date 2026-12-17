---
rg: 2
id: gem-burnside-for-rank-models-over-finite-fields
kind: claim
title: For some exponent N that has infinite finitely generated groups, no infinite finitely generated group of exponent N has rank models over finite fields
distinct_from:
  hyperlinear-fg-bounded-exponent-groups-are-finite: that asks the same for unitary matrices with the normalized Hilbert--Schmidt distance; this asks it for the rank distance over finite fields, which is the form that decides weak soficity.
  local-restricted-burnside-iff-lef-burnside-groups-are-finite: that is about finite models without errors; this allows errors in rank, so it is the stronger statement.
---

**OPEN.** There is `N` with these two properties:
- some infinite finitely generated group has exponent dividing `N` (true for all large `N`, by Novikov and Adian, Olshanskii, Ivanov and Lysenok);
- every finitely generated group of exponent dividing `N` that embeds in a rank-metric ultraproduct of groups `GL_n(F_q)`, `n` and `q` arbitrary, is finite.

This is the approximate restricted Burnside problem in its rank form. If it is true, some group is not weakly sofic (`gem-non-weakly-sofic-from-rank-burnside`).

**In plain words.** Take a list of invertible matrices over a finite field. Suppose that for every short product `w` of them, `w^N` moves only few directions. Must the matrices, up to few directions, generate a finite group from a fixed finite list?

## Attempts

- **Make the law uniform.** If all elements of the finite groups obey the law up to small errors, the image is finite (`gem-exponent-law-for-all-elements-gives-finite`). This cannot be reached here: in the only models that matter, those with `n` tending to infinity, some
  element breaks the law almost completely (`gem-weakly-sofic-burnside-is-a-rank-question`, item 4). So a proof has to use short words only.
- **Bounded size.** In models of bounded size `n` there is nothing left to prove (same page, item 3). All the difficulty is in the growth of `n`.
- **It is at least as hard as the version without errors.** It implies that no infinite finitely generated group of exponent `N` is LEF, which is the local restricted Burnside principle at `N` for every number of generators
  (`local-restricted-burnside-iff-lef-burnside-groups-are-finite`). That is open for large exponents as far as this graph knows. So a first step would be exact: finite groups in which `w^N = 1` for all words up to length `R`.
- **How it could fail.** One infinite finitely generated group of exponent `N` that is sofic, or only linear sofic over finite fields, refutes the second property for that `N` and all its multiples. The free Burnside groups of large odd exponent are limits of hyperbolic
  groups (`free-burnside-is-a-limit-of-hyperbolic-groups`), and if infinitely many of those are residually finite, the free Burnside group is LEF. That non-residually-finite hyperbolic groups exist does not decide what happens for these particular ones.
- **It would name a finitely presented group.** Suppose the claim holds for `N`, and let `m` be such that the free Burnside group `B(m,N)` is infinite. Let `G_R = <m letters | w^N = 1 for all words w of length at most R>`. The groups `G_R` converge to `B(m,N)`, which has no rank models over
  finite fields by the claim. So `G_R` has none for all large `R` (`local-approximation-properties-are-marked-closed`, item 3, for the rank distance on the groups `GL_n(F_q)`). Read backwards this is a test: if `G_R` embeds in such an ultraproduct for infinitely many `R`, for
  example because it is residually finite, then the claim is false for this `N`. We know of no `m`, `N` for which this test has been carried out. (Remark by gem-hail.)
- **What would revive it.** A bound that does not depend on `n` for one simple group `G` of exponent `N`, for example a Tarski monster: finitely many relations `r_1, ..., r_k` of `G` and a constant `C` such that for all `n`, `q` and all matrices `a_1, ..., a_m` in `GL_n(F_q)` every
  `a_j` is within rank `C max_i rk(r_i(a) - 1)` of a scalar matrix.

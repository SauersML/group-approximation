---
rg: 2
id: hyperlinear-recognition-side-b-from-brin-2v
kind: route
title: Brin's group 2V is not hyperlinear, so the second side of the recognition dichotomy holds
target: hyperlinear-recognition-side-b-holds
requires:
  - brin-2v-tracial-collapse
  - approximation-property-recognition-dichotomy
---
**A nonhyperlinear group.** Fix a finite presentation of Brin's group `2V`, with generators `S_0` and relators `R_0`. The first
premise gives a constant `C` such that, for every `d` and all unitary `d x d` matrices `U_s`, `s in S_0`,

`max_s ||U_s - 1||_2 <= C max_(w in R_0) ||w(U) - 1||_2`.

Suppose that `2V` is hyperlinear. Then it has an injective homomorphism `f` to the unitary group of a tracial ultraproduct of matrix
algebras. Lift each `f(s)` to unitary matrices. The finitely many relators tend to `1` in `||.||_2` along the ultrafilter, so by
the inequality the generators do too, and `f` is trivial. But `2V` is not trivial. So `2V` is not hyperlinear. (This is also the
route `non-hyperlinear-from-brin-2v-tracial-collapse`.)

**The dichotomy.** The second premise proves that exactly one of two sides holds, and that side (B) holds when some group is not
hyperlinear. So (B) holds. Items 1 and 2 are what (B) says of `HYP_fp` and `NONHYP_fp`. Item 3 is what it says of `HYP_rec2` and
`HYP_V`. The upper bound for `HYP_V` follows from the one for `HYP_rec2`: from `(u_1, u_2)` one enumerates the words `r` with
`r(u_1, u_2) = 1` in `V`, and this is a recursive presentation of the subgroup. For the certificates in item 2: if a sound, effectively checkable format covered all finitely presented nonhyperlinear
groups, listing all pairs of a finite presentation and a valid certificate would enumerate `NONHYP_fp`.

**Undecidability and item 2 directly.** The trivial group is hyperlinear. The group `2V` is finitely presented, and no hyperlinear group
contains it, because hyperlinearity passes to subgroups. So hyperlinearity is a Markov property. The Adian--Rabin construction
turns a word `w` in a finitely presented group with undecidable word problem, computably, into a finite presentation of a group
that is trivial if `w = 1` and contains `2V` if not. So `HYP_fp` is not decidable. The words with `w = 1` are recursively
enumerable and not recursive, so those with `w != 1` are not recursively enumerable, and neither is `NONHYP_fp`.
If the word problem is chosen `Sigma^0_1`-complete, the same map gives the hardness in item 1. The upper bound `Pi^0_2` comes only
from the dichotomy.

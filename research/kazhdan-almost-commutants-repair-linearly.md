---
rg: 2
id: kazhdan-almost-commutants-repair-linearly
kind: claim
title: "Linear repair: if permutations satisfy the relations of a finitely presented Kazhdan group outside a set B, then a permutation V that commutes with them up to e errors is within C e of a partial bijection that commutes with them up to C |B| errors"
distinct_from:
  kun-expander-decomposition-formalized: "That cuts an almost action into expanding pieces, with an error that tends to zero in an unspecified way. This repairs one almost commuting map, with linear bounds and without cutting."
  finite-groups-are-uniformly-flexibly-stable: "That corrects a uniform almost action of a finite group. Here the group has property (T) and may be infinite, the action itself is not corrected, and only a map that almost commutes with it is improved."
  kazhdan-almost-centralizers-round-in-finite-actions: "That is the case of an honest finite action, where an almost commuting permutation is close to one that commutes exactly. Here the permutations satisfy the relations only outside B, and the repaired map commutes up to C |B| errors."
  ozawa-sos-does-not-round-approximate-actor-to-exact-commutant: "That shows that one cannot repair to an exactly commuting matrix if the relations hold only approximately. This agrees with it: the error C |B| remains."
  kazhdan-consistent-partial-models-round-to-finite-actions: "That corrects the action itself, under a consistency assumption. Here the action stays as it is."
---

**Setting.** `Gamma = <S | R>` is a finitely presented group with property (T), `S` finite. There is a constant `C`, which depends only on this presentation, with the following property. Let `X` be a finite set with a permutation for each letter in `S`. Let `B` be the set of points of `X` that are moved by at least one relator in `R`. For a bijection `V` between two subsets of `X` let `gr(V)` in `X x X` be its graph, and let

`P(V) = sum over s in S of |gr(V) triangle s gr(V)|`,

where `s` acts on `X x X` diagonally. If `V` is a permutation of `X`, then `P(V)` is twice the number of pairs `(s,x)` with `sVx != Vsx`.

**Statement.**

1. For every bijection `V` between two subsets of `X`, for example a permutation, there is a bijection `W` between two subsets of `X` with
   - `|gr(V) triangle gr(W)| <= C P(V)`,
   - `P(W) <= C |B|`.
2. For every permutation `V` of `X` and every word `u` of length `m` in the letters of `S` and their inverses, `uVx = Vux` for all but at most `2C P(V) + m C |B|` points `x` of `X`.

**Why it is useful.** The direct estimate in 2 is `m P(V)`: each letter of `u` can fail to commute with `V`. The statement separates the two sources of error. Failures of commutation are paid once, whatever the length of `u`, and only failures of the relations of `Gamma` are paid for each letter. If `S` acts through an honest action of `Gamma`, then `B` is empty and `W` commutes exactly.

**Sources.** The idea to improve an almost commuting map with property (T), by a cut through its graph in `X x X`, is due to Kun and to Kun and Thom. Theorem 3.4 of their paper *Inapproximability of actions and Kazhdan's property (T)* (https://arxiv.org/abs/1901.03963) says: for a sofic approximation by expander graphs, every `epsilon`-almost automorphism is within `C epsilon` of a `delta`-almost automorphism, for every `delta > 0`, if `epsilon` is small and the graph is large enough. There the repaired map is again a permutation, and expansion is used for this; here it is only a bijection between two subsets. What is added here: the error that remains is bounded by `C |B|`, a multiple of the number of points where a relation fails; the permutations are arbitrary, neither expansion nor a sofic approximation is assumed; and `V` may be a partial bijection. This is what the filling theorem `finite-models-fill-loops-below-the-dehn-function` needs. Alekseev and Thom (https://arxiv.org/abs/2608.05362) also treat partial bijections. We found no statement with the bound `C |B|`, but we did not read all papers on the subject. The proof uses Ozawa's theorem that `Delta^2 - k Delta` is a sum of squares, https://arxiv.org/abs/1312.5431.

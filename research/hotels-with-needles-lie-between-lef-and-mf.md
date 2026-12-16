---
rg: 2
id: hotels-with-needles-lie-between-lef-and-mf
kind: claim
title: Approximation of a group by finite permutations with a phase at each point, exact for the permutations and up to a small error for the phases, is strictly stronger than MF and strictly weaker than LEF
distinct_from:
  abels-prufer-quotient-is-fp-sofic-with-fd-invisible-center: that uses Abels' quotient for soficity and invisibility of its centre in exact representations; here it is the example of a group that satisfies the new condition and is not LEF.
---

**The condition.** Let `V` be a finite set. A *move with needles* on `V` is a pair of a permutation `f` of `V` and a map `d` from `V` to the unit circle: the guest in room `v` goes to room `f(v)`, and the needle of the guest is turned by `d(v)`. The moves form the group `T wr Sym(V)`, that is, the monomial unitary matrices.

A countable group `G` has **finite hotels with needles** if for every finite subset `F` of `G` and every `r > 0` there are a finite non-empty set `V` and a map `p` from `G` to the moves with needles on `V` such that

- for all `g, h` in `F`, `p(g) p(h)` and `p(gh)` send every guest to the same room, and the two turns of the needle differ by at most `r`, as complex numbers;
- for every `g != 1` in `F`, some guest changes the room or is turned by a number `z` with `|z - 1| >= 1`.

`G` is *LEF* if the same holds without needles (all turns equal to 1). `G` is *MF* if it embeds in the unitary group of `prod M_n / sum M_n`, the bounded sequences of matrices modulo those that tend to 0 in norm.

**Theorem.** Let `G` be a countable group.

1. If `G` is LEF, it has finite hotels with needles. If `G` has finite hotels with needles, it is MF.
2. The small error is needed: if the condition holds with `r = 0`, with "`p(g) != 1`" for `g != 1` in `F`, then `G` is LEF.
3. If `G = E/N` with `E` countable and residually finite and `N` central in `E`, then `G` has finite hotels with needles.
4. If `G` has finite hotels with needles, then it has an abelian normal subgroup `N` such that `G/N` is LEF.
5. Both implications in part 1 are strict. Abels' finitely presented solvable group, divided by an infinite cyclic central subgroup, has finite hotels with needles and is not LEF. Houghton's group `H_3` is amenable, so it is MF, but it has no finite hotels with needles.
6. If `G` has finite hotels with needles, then it can be approximated by finite groups with commutator-contractive invariant length functions, in the sense of Thom (arXiv:1005.0823).

**A remark on Thom's class.** Thom wrote (2010) that the class in part 6 "is not known to be bigger than the class of LEF groups". It is bigger, by parts 5 and 6: the quotient of Abels' group is in the class and not LEF. The models are those of Carrión, Dadarlat and Eckhardt (2013). We did not find this remark in the literature, but we searched only for a short time. The class does not contain `H_3`: see `perfect-groups-block-commutator-contractive-models`. This gives a second proof that `H_3` has no finite hotels with needles.

**Attribution.** Part 3 is the construction by induced representations with which Carrión, Dadarlat and Eckhardt (arXiv:1210.4050, Theorem 2.17) proved that `E/N` is MF; their example is Abels' group too. We only observe that their matrices are monomial if one starts with characters. We found no source for the condition itself, or for part 4, in a short search.

**Not known to us.** Is a group with finite hotels with needles always sofic, or at least hyperlinear?

Proof in `monomial-models-with-small-phase-errors`.

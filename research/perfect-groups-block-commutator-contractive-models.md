---
rg: 2
id: perfect-groups-block-commutator-contractive-models
kind: claim
title: A group that is approximable by finite groups with commutator-contractive lengths is LEF modulo a normal subgroup without finitely generated perfect subgroups, so amenable groups and MF groups need not be approximable in this way
distinct_from:
  hotels-with-needles-lie-between-lef-and-mf: that is about monomial matrices, where the kernel is abelian; here the finite groups are arbitrary and only the length function is restricted.
---

**The class.** An invariant length function on a group is a map `l` to `[0,1]` with `l(g) = 0` exactly for `g = 1`, `l(gh) <= l(g) + l(h)`, `l(g^-1) = l(g)` and `l(gh) = l(hg)`. It is *commutator-contractive* if `l([g,h]) <= 4 l(g) l(h)`. A group `G` is *`F_c`-approximable* if there are numbers `c_g > 0` for `g != 1` such that for every finite subset `F` and every `r > 0` there are a finite group `C` with such a length and a map `p : G -> C` with `p(1) = 1`, `l(p(g) p(h) p(gh)^-1) < r` for `g, h` in `F`, and `l(p(g)) >= c_g` for `g != 1` in `F`. Thom (arXiv:1005.0823) studied these groups and proved that Higman's group is not one of them.
Examples of such lengths are `l(g) = ||g - 1||/2` on finite groups of unitary matrices, and the discrete length (1 for all `g != 1`), which gives the LEF groups.

**Theorem.** Let `G` be a countable `F_c`-approximable group. Then `G` has a normal subgroup `N` such that `G/N` is LEF and `N` contains no finitely generated perfect subgroup except 1.

**Consequences.**

1. A finitely generated simple group is `F_c`-approximable if and only if it is LEF.
2. A finitely presented perfect group `!= 1` without finite quotients `!= 1` is not `F_c`-approximable. The same holds for every quotient `!= 1` of such a group. Higman's group is an example; this is Thom's theorem (Corollary 3.3 and Remark 3.4).
3. Houghton's group `H_3` is not `F_c`-approximable. It is finitely presented and amenable, and so it is MF.

**Three remarks of Thom.** In the introduction of the paper (arXiv version of 2010) Thom writes that the class of `F_c`-approximable groups "is not known to be bigger than the class of LEF groups"; that "it is not known whether all amenable groups have the `F_c`-approximation property"; and that it would be interesting to decide whether approximation by unitary groups in the operator norm implies it. The class is bigger: see `hotels-with-needles-lie-between-lef-and-mf`, parts 5 and 6, with the quotient of Abels' group by an infinite cyclic central subgroup. The other two answers are no, by consequence 3.

**A conflict with the literature.** Proposition 5.2 of Holt and Rees (arXiv:1601.01836v5; Pacific J. Math. 287, 2017) says that the class of `F_c`-approximable groups is closed under extension by polycyclic groups. This cannot be right as it stands: `H_3` is an extension of a locally finite group, which is LEF, by `Z^2`. The text before the proposition replaces `Z` by a cyclic group of order `2m + 1` and an average over this cyclic group by a maximum. The elements at the two ends of the interval from `-m` to `m` have errors that are not small. An average does
not see them, a maximum does. If the quotient is finite, there are no ends, and the argument is correct. As far as we can see, no other result of that paper uses the proposition. The proposition and the text before it are the same in the last arXiv version and in the journal (page 408; the published version is open in the [repository of the University of Warwick](https://wrap.warwick.ac.uk/82953)), and the definition there (pages 394 and 395) is Thom's.

**A short way to `H_3`.** With two known results consequence 3 takes a few lines. Suppose that `H_3` is `F_c`-approximable, by finite groups `C`. The elements of `C` of length at most `1/8` generate a nilpotent normal subgroup `K` (Thom, Proposition 2.6). `H_3` is finitely presented, so if the errors are small enough, all relators fall into `K`, and we get a homomorphism from `H_3` to the finite group `C/K`. It kills the infinite simple group of the even permutations with finite support. So a copy of the alternating group on five points in it is
approximated by the nilpotent groups `K`. This is impossible, because a finitely generated perfect group `!= 1` cannot be approximated by finite solvable groups, with any invariant length functions (Nikolov, Schneider and Thom, arXiv:1703.06092, Theorem 1).

**Attribution.** So the two answers above, and the conflict with Proposition 5.2, follow quickly from results that were in print by 2018. Since 23 September 2026 the same short way also works with OpenAI's infinite finitely presented simple amenable group in place of `H_3`. What we add is the observation, the general form of the theorem, and a direct proof of the last step for commutator-contractive lengths, which does not use the theorem of Nikolov, Schneider and Thom. The induction in this proof is modelled on Thom's Theorem 3.2. The example `H_3` was found by the referee of the page on needles, and the short way was written out by another reader of the project. We found no earlier answer to the two questions and no correction of
Proposition 5.2, in a few web searches and among the titles of the papers that cite Thom, Holt and Rees, or Nikolov, Schneider and Thom (four of these papers were searched by text).

**Not known to us.** Is every countable `F_c`-approximable group MF, sofic or hyperlinear? (It is weakly sofic by definition.) Is every solvable group `F_c`-approximable?

Proof in `small-elements-are-nilpotent-and-perfect-words-die`.

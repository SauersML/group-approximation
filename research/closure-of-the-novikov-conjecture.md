---
rg: 2
id: closure-of-the-novikov-conjecture
kind: claim
title: "The Novikov conjecture passes to directed colimits and up from finite index; passing to quotients by acyclic normal subgroups is the whole conjecture"
distinct_from:
  one-fp-group-tests-the-novikov-conjecture: that builds one group that decides the conjecture; this lists some operations that keep the conjecture true, and one operation for which this is equivalent to the conjecture for all groups.
---

**Mostly known.** Part 1 is, up to a standard translation, a theorem of Lück and Schick, and the main step of part 5 is in a paper of Leary; see "Earlier work". This page collects such facts for the Novikov conjecture itself, with short proofs.

Say that a group `G` has property (Nov) if the Novikov conjecture (`novikov-conjecture-for-all-groups`) holds for `G` and all classes in `H^*(BG; Q)`.

1. **Directed colimits.** If all groups of a directed system have (Nov), with any structure maps, then so does the colimit.
2. **Homology-injective maps.** If `H → G` is injective on rational homology and `G` has (Nov), then so does `H`.
3. **Up from finite index.** If a subgroup of finite index in `G` has (Nov), then so does `G`.
4. **A criterion for extensions by Z.** Let `K` have (Nov), let `t` be an automorphism of `K`, and let `A` be the rational L-theory assembly map of `K`. Its source in degree `n` is `H_n(K)`, the sum of all `H_{n-4i}(BK; Q)`. The semidirect product of `K` with `Z` along `t` does not have (Nov) if and only if for some `n` there are `x ∈ L_n(ZK) ⊗ Q` and `h ∈ H_n(K)` with `x − t x = A(h)` and `h` not of the form `h' − t h'`. The class `h` may have mixed degree. This part rests on two standard facts of surgery theory that are quoted in the proof; we have not opened their sources.
5. **Quotients.** Every group is a quotient `T/P` of a group `T` with (Nov) by an acyclic normal subgroup `P`. So all groups have (Nov) if and only if (Nov) passes to all such quotients.

**What it says.** The closure property in part 5 is enough: it implies the conjecture for all groups. It is not the only one of this kind. Acyclic groups have (Nov), because there the difference of the higher signatures only involves the ordinary signature, and every group embeds in an acyclic group. So passing to subgroups is also equivalent to the whole conjecture.

**What it does not say.** It decides nothing, and it does not narrow down where a counterexample could be, because every group is such a quotient. For that see `one-fp-group-tests-the-novikov-conjecture`.

**Open in part 3.** The way down to a subgroup of finite index is not covered: transfer only sees the sum over the conjugates of a class.

**Earlier work.**
- Lück and Schick, [arXiv:2612.09636](https://arxiv.org/abs/2612.09636), first theorem of the section on inheritance: rational injectivity of assembly maps passes to directed colimits with arbitrary structure maps. For L-theory and the trivial family this gives part 1, with the identification quoted in part 4 of the proof. The proof here is more elementary and uses no assembly map.
- Leary, *A metric Kan--Thurston theorem* ([arXiv:1009.1540](https://arxiv.org/abs/1009.1540)), section on assembly conjectures, for the family of finite subgroups and a continuous theory for which the conjecture holds for CAT(0) cubical groups, such as L-theory after inverting 2: for the group `T → G` made by his construction, the assembly conjecture holds for `T`, and it holds for `G` if and only if `T → G` induces an isomorphism of the theory. Part 5 is a version of this for injectivity. Leary credits Block for the earlier case of the Baum--Connes conjecture for torsion-free groups.
- Ogle and Ye, *A remark on the Isomorphism Conjectures* ([arXiv:1109.6356](https://arxiv.org/abs/1109.6356)): the Novikov conjecture holds for all groups if the rational L-theory assembly map, taken over the family of finite subgroups, is an isomorphism for all acyclic groups.
- Parts 2 and 3 are routine and may well be in print. Two web searches on 17 December 2026 (excerpts only) showed no such list for the Novikov conjecture itself.

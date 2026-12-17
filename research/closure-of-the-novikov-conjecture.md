---
rg: 2
id: closure-of-the-novikov-conjecture
kind: claim
title: "The Novikov conjecture passes to directed colimits and up from finite index; passing to quotients by acyclic normal subgroups is the whole conjecture"
distinct_from:
  one-fp-group-tests-the-novikov-conjecture: that builds one group that decides the conjecture; this lists the operations under which the class of groups satisfying it is closed, and one operation for which closure is equivalent to the conjecture for all groups.
---

**Status:** open claim. A written proof exists (`research/artifacts/drafts-1217/closure-of-the-novikov-conjecture-draft.md`); nobody but its author has read it.

Say that a group `G` satisfies N if the Novikov conjecture (`novikov-conjecture-for-all-groups`) holds for `G` and all classes in `H^*(BG; Q)`.

1. **Directed colimits.** If all groups of a directed system satisfy N, with any structure maps, then so does the colimit.
2. **Homology-injective maps.** If `H → G` is injective on rational homology and `G` satisfies N, then so does `H`.
3. **Up from finite index.** If a subgroup of finite index in `G` satisfies N, then so does `G`.
4. **Extensions by Z.** Let `N` satisfy N, let `t` be an automorphism of `N`, and let `A` be the rational L-theory assembly map of `N`. Then the semidirect product of `N` with `Z` along `t` fails N if and only if there are an `x` in some `L_n(ZN) ⊗ Q` and a homology class `h` of `N` with `x − t x = A(h)` and `h` not of the form `h' − t h'`.
5. **Quotients.** N holds for all groups if and only if it passes from `T` to `T/P` for every acyclic normal subgroup `P` of `T`.

**What it says.** Part 5 names the smallest class that must contain a counterexample. Start with the fundamental groups of finite locally CAT(0) cube complexes, for which N is known. Close under directed colimits and quotients by acyclic normal subgroups. This gives all groups, and by part 1 the colimits are harmless. So if the conjecture fails, it fails at such a quotient.

**What it does not say.** It decides nothing about the conjecture.

**Open in part 3.** The way down to a subgroup of finite index is not covered: transfer only sees the sum over the conjugates of a class.

**Earlier work.** Ogle and Ye, *A remark on the Isomorphism Conjectures* ([arXiv:1109.6356](https://arxiv.org/abs/1109.6356)), show that the Novikov conjecture holds for all groups if the rational L-theory assembly map is an isomorphism for all acyclic groups. Part 5 uses the same first step, the Kan--Thurston theorem, in the form of Leary ([arXiv:1009.1540](https://arxiv.org/abs/1009.1540), Theorem A). The other parts are routine and may well be known. Two web searches on 17 December 2026 (excerpts only) showed no such list for the Novikov conjecture itself.

---
rg: 2
id: gem-weakly-sofic-amalgams-over-finite-groups
kind: claim
title: The free product of two weakly sofic groups amalgamated over a finite subgroup is weakly sofic
distinct_from:
  gem-weak-glue-needs-only-the-edge-groups: that settles the case in which the finite subgroup survives in sofic quotients of the two groups; this asks it for all weakly sofic groups.
  elek-szabo-amalgams-over-amenable-subgroups-are-sofic: that is the theorem for sofic groups, over every amenable subgroup.
  gem-glue-is-free-for-weak-soficity: that reformulates it as the existence of a common weakly sofic group.
---

**OPEN.** Let `A` and `B` be weakly sofic groups with a common finite subgroup `C`. Is `A *_C B` weakly sofic? Equivalently: do two embeddings of a finite group in weakly sofic groups become conjugate in some weakly sofic group? The same question for infinite cyclic and for amenable `C` is open too, as far as this graph shows.

**What is known.** `gem-weak-glue-needs-only-the-edge-groups` (a written proof, not yet read by anybody else): yes if `C` embeds in a sofic image of `A` and in a sofic image of `B`. For `C` of prime order only one case is left: `C` lies in a subgroup of `A` or of `B` that has no nontrivial sofic quotient. A first test: `A` a finitely generated simple weakly sofic group that is not sofic, with an element of
order 2, and `B` finite.

## Attempts

- **Repair the almost-copy of `C` in a finite model.**
  - *Idea.* In a finite group `K` with a length that imitates `A`, the image of `C` is only an almost-copy. Correct it by small elements to a true copy, then glue the finite models along `C`.
  - *What works.* For shuffles and for matrices with the rank distance one corrects on a small part that is invariant under the almost-copy.
  - *Where it breaks.* Let small mean "covered by a few shifted copies of the bad places", as in `gem-weakly-sofic-by-cover-sofic-is-weakly-sofic`. The correction changes the group of shifts, and the new shifts can carry the bad places everywhere. If instead every bad place gets new copies of the whole finite set attached to it, one long word can lead each point of the old set to a bad place of its own copy, all at the same time.
  - *What would revive it.* For every finite group `K` with a length and every map `C -> K` with small errors: a finite group that contains `K`, with a length that is nearly the old one on a given finite part of `K`, and a true homomorphism from `C` to it that is near the given map.
- **Glue two finite groups with lengths that agree on `C`.**
  - *Idea.* If `K` and `L` are finite groups with lengths that agree on the common subgroup `C`, find a finite group that contains both, with a length close to the given ones.
  - *Where it breaks.* Only the finite group is missing. A finite quotient of `K *_C L` in which the images of `K` and `L` keep their lengths would have to be found among the finite quotients of a virtually free group, and products of conjugacy classes in such groups are not known to be closed in the profinite topology. No argument was found.
- **Infinite cyclic `C`: an extra commuting letter.**
  - *What works.* Let `g in A` and `h in B` have infinite order. In the unrestricted wreath product of `A x B` by `Z = <s>`, which is weakly sofic, the elements `gs` and `hs` are both conjugate to `s`, by the functions `n -> g^n` and `n -> h^n`; here `g` and `h` stand for constant functions.
  - *Where it breaks.* To get rid of `s` one needs a homomorphism from `A` to `Z` that sends `g` to a generator.

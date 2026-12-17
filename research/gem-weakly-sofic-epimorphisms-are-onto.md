---
rg: 2
id: gem-weakly-sofic-epimorphisms-are-onto
kind: claim
title: Among weakly sofic groups a subgroup never determines an element outside it, so every epimorphism of weakly sofic groups is onto, unlike for sofic and for hyperlinear groups
distinct_from:
  sofic-groups-have-nonsurjective-epimorphisms: that shows that epimorphisms need not be onto among sofic and among hyperlinear groups; this shows that they are always onto among weakly sofic groups.
  gem-glue-is-free-for-weak-soficity: that is the criterion for glued groups, used here as input; this is what it says about epimorphisms and dominions.
  residually-finite-doubles-are-weakly-sofic: that is about doubles of residually finite groups; here the factor is any weakly sofic group, and the conclusion is about homomorphisms.
---

**Definitions.** Let `C` be a class of groups. A homomorphism `f: B -> A` in `C` is an *epimorphism* of `C` if any two homomorphisms `p, q` from `A` to a group in `C` with `p f = q f` are equal. For `H <= A` in `C` the *dominion* of `H` is the set of all `a` in `A` with
`p(a) = q(a)` for any two homomorphisms `p, q` from `A` to a group in `C` that agree on `H` (Isbell).

**Statement.** Let `C` be the class of weakly sofic groups.

1. The dominion of every subgroup `H` of a group `A` in `C` is `H` itself.
2. Every epimorphism of `C` is onto.

**The contrast.** For the class of sofic groups, and for the class of hyperlinear groups, both parts fail (`sofic-groups-have-nonsurjective-epimorphisms`, given the preprints named there).

**What it excludes.** One plan for a group that is not weakly sofic was: find a weakly sofic `S` with a proper subgroup `H` such that any two imitations of `S` that agree on `H` agree on `S`, and glue two copies of `S` along `H`. For sofic and for hyperlinear groups this plan
works. By part 1 there is no such pair for weakly sofic groups.

**What it does not say.** It does not say that two weakly sofic groups with a common subgroup always lie together in one weakly sofic group. Two copies of the same group are special, because the double folds back onto one copy.

**Literature.** We made no literature search for this formulation and claim no novelty.

## Attempts

- **A hidden door as a road to a group that is not weakly sofic.** It breaks at the first step: the double of `S` along `H` maps onto `S` by folding, this is injective on both copies, so the kernel is free and does no harm.
- **With one more letter that carries `S` onto `H`.** Also excluded, by Statement 3 of `gem-glue-is-free-for-weak-soficity`.
- **What would revive it.** Two different weakly sofic groups `A` and `B` with a common subgroup, where no weakly sofic group contains both in a fitting way. Folding says nothing there.

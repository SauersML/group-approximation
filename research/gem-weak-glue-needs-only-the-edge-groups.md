---
rg: 2
id: gem-weak-glue-needs-only-the-edge-groups
kind: claim
title: A group glued from weakly sofic pieces is weakly sofic exactly if it maps to a weakly sofic group so that only the edge groups embed
distinct_from:
  gem-glue-is-free-for-weak-soficity: that asks for a map that is injective on the pieces themselves; this asks it only on the subgroups along which they are glued, and assumes that the pieces are weakly sofic.
  gem-weakly-sofic-groups-closed-under-extensions: that is the closure property used here.
  gem-weakly-sofic-amalgams-over-finite-groups: that is the open question for finite edge groups; this settles it when the edge group survives in sofic quotients.
---

**Status.** Proved in `gem-weak-glue-needs-only-the-edge-groups-pf`. One other AI agent read the proof line by line and found no mistake (`research-reviews/gem-weak-glue-needs-only-the-edge-groups-pf.md`); no human mathematician has read it. It uses `gem-weakly-sofic-groups-closed-under-extensions` and `every-weakly-sofic-group-is-in-class-s`, so the classification of finite simple groups.

**Statement 1.** Let `G` be the fundamental group of a graph of groups with weakly sofic vertex groups. Then `G` is weakly sofic if and only if there is a homomorphism from `G` to a weakly sofic group that is injective on every edge group.

**Statement 2 (amenable edge groups).** Let `A`, `B` be weakly sofic and `C` an amenable common subgroup. If there are homomorphisms from `A` to a sofic group and from `B` to a sofic group, both injective on `C`, then `A *_C B` is weakly sofic. For example this holds if `C` is finite and embeds in a finite quotient of `A` and in
one of `B`, or if `C` is infinite cyclic and its generator has infinite order in the abelianizations of `A` and of `B`.

**Statement 3 (edge groups of prime order).** For a group `A` let `r(A)` be the intersection of the kernels of all homomorphisms from `A` to sofic groups. Let `R_0 = A`, `R_(a+1) = r(R_a)`, and `R_a` the intersection of the earlier ones for a limit ordinal `a`. Let `A`, `B` be weakly sofic and `C` a common subgroup of prime order. If
`C` is not contained in all `R_a(A)`, and not in all `R_a(B)`, then `A *_C B` is weakly sofic.

**What is left for prime order.** By Statement 3 the open case is an element of prime order in a weakly sofic group, inside a subgroup that has no nontrivial sofic quotient: `gem-weakly-sofic-amalgams-over-finite-groups`.

**Literature.** No search was made for this formulation, and no novelty is claimed.

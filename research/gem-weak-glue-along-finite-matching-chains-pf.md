---
rg: 2
id: gem-weak-glue-along-finite-matching-chains-pf
kind: route
title: Climb the common chain one step at a time, and in each step replace the vertex groups by sofic quotients in which the edge groups survive
target: gem-weak-glue-along-finite-matching-chains
requires: [gem-weak-glue-needs-only-the-edge-groups, gem-weakly-sofic-groups-closed-under-extensions, every-weakly-sofic-group-is-in-class-s]
---

Notation and Statement 1 are those of `gem-weak-glue-needs-only-the-edge-groups`. We write `R_a = R_a(A)` and `S_a = R_a(B)`. They are characteristic subgroups, and all `A/R_a` and `B/S_a` are weakly sofic; both facts are shown in the proof of Statement 3 there.

**The ordinals.** At a limit ordinal `a` the group `C n R_a` is the intersection of a descending chain of subgroups of the finite group `C`, so it is equal to an earlier one. So the value of `C n R_a` drops only from an ordinal to its successor, and for each `i < k` there is a last ordinal `a_i` with `C n R_(a_i) = N_i`. Then `C n R_(a_i + 1) = N_(i+1)`. Put `a_k = a_(k-1) + 1`. In the same way we get
`a'_0, ..., a'_k` for `B`. Note that `a_i + 1 <= a_(i+1)`.

**The ladder.** `C/N_i` embeds in `A/R_(a_i)` and in `B/S_(a'_i)`. Let

    T_i = A/R_(a_i) *_(C/N_i) B/S_(a'_i),    i = 0, ..., k.

*`T_0` is weakly sofic,* because `N_0 = C`, so it is a free product of two weakly sofic groups.

*If `T_i` is weakly sofic, so is `T_(i+1)`.* Let `K` be the kernel of the natural map `T_(i+1) -> T_i`. It acts on the Bass--Serre tree of `T_(i+1)`. Its vertex stabilizers are conjugates of `R_(a_i)/R_(a_(i+1))` and `S_(a'_i)/S_(a'_(i+1))`, and its edge stabilizers are conjugates of `N_i/N_(i+1)`. Replace the vertex groups by the quotients
`R_(a_i)/R_(a_i + 1)` and `S_(a'_i)/S_(a'_i + 1)`, which are sofic. This makes sense, because `R_(a_i + 1)` is normal in `A` and `S_(a'_i + 1)` in `B`. The edge groups still embed: write `R = R_(a_(i+1))`. It lies in `R_(a_i + 1)`, so by the modular law

    N_i R n R_(a_i + 1) = (N_i n R_(a_i + 1)) R = N_(i+1) R = R,

since `N_(i+1)` lies in `R`. For the other edges at the same vertex, conjugate by elements of `A`; the same for `B`. So `K` maps to the fundamental group of a graph of sofic groups with finite edge groups, injectively on the edge groups. This group is sofic, as shown in the proof of `gem-weak-glue-needs-only-the-edge-groups`. The vertex groups of `K` are weakly sofic, so `K` is weakly sofic by Statement 1. As
`T_(i+1)/K` is a subgroup of `T_i`, the group `T_(i+1)` is weakly sofic by the extension theorem.

**The end.** `N_k = 1`, so the natural map `A *_C B -> T_k` is injective on `C`, and `T_k` is weakly sofic. By Statement 1, `A *_C B` is weakly sofic. []

**The corollary.** `R_a` is normal in `A`, so `C n R_a` is normal in `C`. If `C` is simple, the values can only be `C` and `1`. By the assumption both occur, for `A` and for `B`. So the chain is `C > 1` on both sides. []

---
rg: 2
id: gem-weak-glue-needs-only-the-edge-groups-pf
kind: route
title: The kernel of a map that is injective on the edge groups is a free product, and the extension theorem does the rest
target: gem-weak-glue-needs-only-the-edge-groups
requires: [gem-weakly-sofic-groups-closed-under-extensions, every-weakly-sofic-group-is-in-class-s, elek-szabo-amalgams-over-amenable-subgroups-are-sofic, elek-szabo-sofic-permanence]
---

**Statement 1.** If `G` is weakly sofic take the identity. Conversely let `f : G -> W` be injective on the edge groups, `W` weakly sofic, `K = ker(f)`. `G` acts on its Bass--Serre tree. The stabilizers of edges are the conjugates of the edge groups, and `K` meets each of them only in `1`.
So `K` acts with trivial edge stabilizers, and by Bass--Serre theory `K` is the free product of a free group and of groups `K n g G_v g^-1`, one for each `K`-orbit of vertices. These are weakly sofic, and so are free groups; free products of any number of weakly sofic groups are weakly sofic by `every-weakly-sofic-group-is-in-class-s`. So `K` is weakly sofic.
`G/K` is a subgroup of `W`. By `gem-weakly-sofic-groups-closed-under-extensions`, `G` is weakly sofic. []

**Graphs of sofic groups with amenable edge groups.** They have sofic fundamental groups. For an amalgam this is `elek-szabo-amalgams-over-amenable-subgroups-are-sofic`. For an HNN extension take the kernel of the map to `Z` that sends the stable letter to `1` and the base to `0`. It is an increasing union of iterated amalgams of copies of the base along copies of the edge group, so it is sofic; and
an extension of a sofic group by `Z` is sofic (`elek-szabo-sofic-permanence`). A finite graph is a sequence of these two steps, and for an infinite graph every finitely generated subgroup lies in the group of a finite connected subgraph.

**Statement 2.** Let `A -> A'` and `B -> B'` be the homomorphisms to sofic groups. They are injective on `C`, so they give a homomorphism `A *_C B -> A' *_C B'`, injective on `C`. The target is sofic, because `C` is amenable. Use Statement 1. In the first example the sofic groups are finite; in the second take `A' = B' = Q`,
the rational numbers: an element of infinite order in an abelian group is sent to `1` by some homomorphism to `Q`, because `Q` is divisible. []

**Statement 3.** `A/r(A)` is a subgroup of a direct product of sofic groups, so it is sofic. The subgroups `R_a` are characteristic in `A`. *All `A/R_a` are weakly sofic:* `A/R_(a+1)` is an extension of the sofic group `R_a/R_(a+1)` by `A/R_a`; for a limit ordinal `a`, `A/R_a` is residually weakly sofic. The same for `B`.

Let `b` be the least ordinal such that `C` is not in `R_b(A)`. It is not `0`, and not a limit, because `C` would lie in the intersection of the earlier ones. So `b = a + 1`, `C <= R_a(A)`, and `C n R_(a+1)(A) = 1`, because `C` has prime order. Let `a'` be the same for `B`. Write `R = R_a(A)`, `R^+ = R_(a+1)(A)`, `S = R_a'(B)`, `S^+ = R_(a'+1)(B)`.

As `C` lies in `R` and in `S`, there is a homomorphism `G = A *_C B -> A/R * B/S`. The target is weakly sofic. Let `K` be the kernel. It is normal in `G`, contains `C`, and `K n A = R`, `K n B = S`. So `K` is the fundamental group of a graph of groups whose vertex groups are the groups `g R g^-1` and `g S g^-1`, for some `g in G`, and whose edge groups are conjugates `g C g^-1`.
Replace each vertex group by its quotient `g (R/R^+) g^-1` or `g (S/S^+) g^-1`. This makes sense, because `R^+` is normal in `A` and `S^+` in `B`. The edge groups still embed: an edge group in `g R g^-1` has the form `g a C a^-1 g^-1` with `a in A`, and it meets `g R^+ g^-1` in `g a (C n R^+) a^-1 g^-1 = 1`; similarly for `S`.
So `K` maps to the fundamental group of a graph of sofic groups with finite edge groups, injectively on the edge groups. The target is sofic. By Statement 1, `K` is weakly sofic. And `G/K` is a subgroup of `A/R * B/S`, so weakly sofic. By `gem-weakly-sofic-groups-closed-under-extensions`, `G` is weakly sofic. []

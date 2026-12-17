---
rg: 2
id: gem-weakly-sofic-epimorphisms-are-onto-pf
kind: route
title: Glue two copies along the subgroup and fold them back onto one
target: gem-weakly-sofic-epimorphisms-are-onto
requires: [gem-glue-is-free-for-weak-soficity]
---

Let `A` be weakly sofic and `H <= A`. Let `D = A *_H A` be the amalgam of two copies of `A` along `H`, with the two inclusions `i, j: A -> D`.

**`D` is weakly sofic.** The folding map `D -> A` that is the identity on each copy is well defined, since the two identities agree on `H`. It is injective on both copies, and `A` is weakly sofic. By Statement 1 of `gem-glue-is-free-for-weak-soficity`, `D` is weakly sofic.

**1.** The homomorphisms `i` and `j` agree on `H`. If `a` is in `A` but not in `H`, then `i(a) != j(a)`, because in an amalgam the two factors meet exactly in the amalgamated subgroup: `i(a) = j(a)` would lie in `i(A)` and in `j(A)`, so in `i(H)`, and `i` is injective. So `a` is not in the
dominion of `H`. The dominion contains `H`, so it is `H`.

**2.** Let `f: B -> A` be an epimorphism of weakly sofic groups, and take `H = f(B)`. Then `i f = j f`, so `i = j`. By 1 this means `H = A`. []

---
rg: 2
id: residually-solvable-by-weakly-sofic-is-weakly-sofic-proof
kind: route
title: Remove the kernel one abelian or finite layer at a time and use that weak soficity is a residual property
target: residually-solvable-by-weakly-sofic-is-weakly-sofic
requires: [approximation-by-extension-closed-finite-classes, closure-weakly-sofic-class-permanence]
---

Let `V` be the class of all finite groups in `approximation-by-extension-closed-finite-classes`. Then V-approximable means weakly sofic, `pi` is the set of all primes, and `S_V` is the class `S` of `closure-weakly-sofic-class-permanence`, which contains all sofic groups. By parts 1 and 2 of `approximation-by-extension-closed-finite-classes`, `S` is closed under subgroups, membership in `S` is a residual property, and `S` is closed under extensions with residually finite quotient and kernel in `S`, and under extensions with abelian kernel and quotient in `S`.
None of this uses a deep theorem. By part 3 of the same theorem, which uses Nikolov--Segal, every weakly sofic group is in `S`. So it is enough to prove: if `E/K in S`, then `E in S`. Below, "weakly sofic" may be read as "in `S`" throughout.

**Residually solvable kernel.** The derived subgroups `K^(i)` are normal in `E`. By induction on `i`, `E/K^(i)` is weakly sofic: the kernel of `E/K^(i+1) -> E/K^(i)` is abelian. The intersection of the `K^(i)` is trivial, so `E` is residually weakly sofic, hence weakly sofic.

**Finite kernel.** Let `K` be finite. The centralizer `E_0` of `K` in `E` has finite index and is normal. `E_0 n K` is the center of `K`, which is abelian, and `E_0/(E_0 n K)` embeds in `E/K`. So `E_0` is weakly sofic. `E/E_0` is finite, so `E` is weakly sofic.

**Finitely generated residually finite kernel.** For `i >= 1` let `K_i` be the intersection of the subgroups of `K` of index at most `i`. There are finitely many, so `K_i` has finite index in `K`; it is characteristic in `K`, so normal in `E`. The kernel `K/K_i` of `E/K_i -> E/K` is finite, so `E/K_i` is weakly sofic. The intersection of the `K_i` is trivial. So `E` is weakly sofic. []

**The examples.** Let `A` be residually solvable and `G` weakly sofic, acting on `I`. The kernel `A^I` of `A^I x| G -> G` is residually solvable, because the `i`-th derived subgroup of `A^I` lies in `(A^(i))^I`. So `A^I x| G` and its subgroup, the restricted wreath product, are weakly sofic. Let `J` be the free product of copies of `A` over `I`, and let `J_0` be the kernel of the map from `J` to
the direct sum of the copies. `J_0` meets the conjugates of the factors trivially, so it is free by Kurosh. `J_0` is also the kernel of the map from `J x| G` onto the restricted wreath product. Free groups are residually solvable, so `J x| G` is weakly sofic. []

---
rg: 2
id: herzog-schoenheim-one-nonabelian-factor-type-proof
kind: route
title: The density of the maximal indices of N is at most that of S, so the solvable-quotient criterion applies
target: herzog-schoenheim-one-nonabelian-factor-type
requires: [herzog-schoenheim-solvable-quotient-criterion, simple-groups-maximal-index-density, herzog-schoenheim-finite-solvable-groups]
---
Notation as in [[herzog-schoenheim-solvable-quotient-criterion]]: `δ(N)` is the density of the integers divisible by the index of a proper subgroup of `N`, and `Π(G)` is the product of `p/(p-1)` over the primes dividing `|G|`.

If `N = 1`, then `G` is solvable and [[herzog-schoenheim-finite-solvable-groups]] applies. Let `N != 1`, with composition series `1 = N_0 < ... < N_r = N` and factors isomorphic to `S`. For `H <= N` the index `[N:H]` is the product over `j` of the indices of `(H ∩ N_j)N_{j-1}/N_{j-1}` in `N_j/N_{j-1} ≅ S`. If `H != N`, one of these is the index of a proper subgroup of `S`. So every index of a proper subgroup of `N` is divisible by the index of a proper subgroup of `S`, and `δ(N) <= δ(S)`.

Every prime dividing `|G|` divides `|Aut S|`, so `Π(G) <= Π(|Aut S|)`. By [[simple-groups-maximal-index-density]], `Π(G)δ(N) <= Π(|Aut S|)δ(S) <= 1`. The quotient `G/N` is solvable, and satisfies the conjecture by [[herzog-schoenheim-finite-solvable-groups]]. The criterion gives the claim. ∎

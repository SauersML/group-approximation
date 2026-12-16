---
rg: 2
id: order-k-exponential-permutations-for-k-at-least-five-proof
kind: route
title: Extend the sofic cyclic amalgam by its rotation and apply the Kassabov--Kuperberg--Riley equivalence
target: order-k-exponential-permutations-for-k-at-least-five
requires:
  - higman-groups-on-five-or-more-generators-are-sofic
  - long-cyclic-amalgams-are-sofic
  - bs1m-higman-sofic-quotients-iff-exponential-permutations
  - elek-szabo-sofic-permanence
---
In the notation of `bs1m-higman-sofic-quotients-iff-exponential-permutations`, `Hbar_k(BS(1,m))` is the group
`< a_1, ..., a_k | a_i^(-1) a_(i+1) a_i = a_(i+1)^m >`. It is sofic for `k >= 5` by
`higman-groups-on-five-or-more-generators-are-sofic`. `H_k(BS(1,m))` is its extension by the cyclic group of order
`k` that rotates the generators, so it is sofic by the third part of `elek-szabo-sofic-permanence`.

`BS(1,m)` embeds in `Hbar_k(BS(1,m))` by `long-cyclic-amalgams-are-sofic`, hence in `H_k(BS(1,m))`. So `H_k(BS(1,m))`
itself is a sofic quotient of `H_k(BS(1,m))` into which `BS(1,m)` injects. Item 3 of
`bs1m-higman-sofic-quotients-iff-exponential-permutations` gives the permutations.

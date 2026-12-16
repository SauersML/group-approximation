---
rg: 2
id: periodic-minimal-nonsofic-unbounded-exponent-proof
kind: route
title: "Apply the prime-order monster theorem to a hyperbolic group without nontrivial sofic quotients"
target: periodic-minimal-nonsofic-unbounded-exponent
requires: [hyperbolic-groups-have-prime-order-monsters]
---

**Quoted theorem.** H. Sandhu, A. Thom, *An example of a non-sofic hyperbolic group*, https://arxiv.org/abs/2610.24836, Corollary B: "There exists a nontrivial torsion-free word-hyperbolic group which has no nontrivial sofic quotient."

*General form.* Let `H` be non-elementary, torsion-free and hyperbolic without nontrivial quotients in `𝒫`. Let `T` be one of the `2^aleph_0` quotients of `H` given by `hyperbolic-groups-have-prime-order-monsters`. It is infinite, so it is a nontrivial quotient of `H`, so it is not in `𝒫`. Its nontrivial proper subgroups are cyclic of prime order, so
they are in `𝒫`.

*Sofic groups.* Let `𝒫` be the class of sofic groups; it contains all finite groups. Let `H` be the group of Corollary B. It is non-elementary: an elementary torsion-free group is trivial or infinite cyclic; `H` is nontrivial, and `Z` is sofic, so it is a nontrivial sofic quotient of itself. Hence the general form applies. The groups `T` are periodic, their proper subgroups are
finite, hence sofic, and the orders of their elements are unbounded. ∎

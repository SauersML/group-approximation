# Not every group in the class of Monod and Shalom is acylindrically hyperbolic

A countable group G is in the class C_reg of Monod and Shalom if its second bounded cohomology with coefficients in the regular representation, H²_b(G; ℓ²(G)), is not zero. All countable acylindrically hyperbolic groups are in this class (Hamenstädt; Hull and Osin, [arXiv:1203.5436](https://arxiv.org/abs/1203.5436)). I. Belegradek asked about the converse in *Topology of open nonpositively curved manifolds* ([arXiv:1306.1256](https://arxiv.org/abs/1306.1256), version 3, Question 8.2):

> Is every group in C_reg acylindrically hyperbolic?

**The answer is no.**

## The theorems

1. There is a countable group G with H²_b(G; ℓ²(G)) ≠ 0, for real and for complex coefficients, in which every element has finite order or is conjugate to its square, and which is not acylindrically hyperbolic.
2. A group in which every element has finite order or is conjugate to its square is not acylindrically hyperbolic.

The statements are in `MonodShalomNotAcylindrical/Challenge.lean`, with all definitions. A hyperbolic space is a geodesic space there, as in Osin's papers.

## The idea

* If every element g has finite order or is conjugate to g², then in an action on a hyperbolic space no element moves points linearly fast. For an acylindrical action this forces bounded orbits, so the action is elementary.
* Bounded 2-cocycles with values in a Hilbert space extend, with the same bound, over an HNN extension with cyclic edge groups. So they survive an infinite tower of such extensions, in which one element after the other is made conjugate to its square.
* Start with the free product of a group of order three and an infinite cyclic group. The orientation of triples in the group of order three, times an invariant vector of ℓ²(G), gives a bounded cocycle. It extends to the whole tower and is not the coboundary of a bounded cochain.

## What was known

* E. Breuillard, M. Kalantar, M. Kennedy and N. Ozawa ([arXiv:1410.2518](https://arxiv.org/abs/1410.2518), version 3, after Theorem 6.5) write that the classes C_reg and D_reg "both properly contain the class of acylindrically hyperbolic groups". For C_reg this says that the answer is no. They give no example, proof or reference for the word "properly", and we found none in the literature. So the answer may have been known to experts; what is offered here is an example with a checked proof.
* For the class D_reg of A. Thom, torsion groups constructed by D. Osin are examples of groups that are not acylindrically hyperbolic. A. Minasyan and D. Osin ([arXiv:1310.6289](https://arxiv.org/abs/1310.6289)) discuss the known examples.
* The core of the extension of bounded cocycles over trees is due to M. Bucher, M. Burger, R. Frigerio, A. Iozzi, C. Pagliantini and M. B. Pozzetti ([arXiv:1305.2612](https://arxiv.org/abs/1305.2612)), for trivial real coefficients. For free products the idea goes back to P. Rolli ([arXiv:0911.4234](https://arxiv.org/abs/0911.4234)).
* The tower of HNN extensions is the classical construction of G. Higman, B. H. Neumann and H. Neumann.

The sources with an arXiv number were read only in the parts that are used here.

## What is not formalized

* The group is **not** claimed to be finitely generated, torsion-free or simple. The public repository SauersML/group-approximation has written proofs that there are finitely generated torsion groups in C_reg, and a torsion-free simple example. These are proofs on paper; neither is part of this package or checked in Lean.
* Finitely presented groups are not treated. Minasyan and Osin ask whether the conditions "in C_reg", "in D_reg" and "acylindrically hyperbolic" are equivalent for them.
* That all countable acylindrically hyperbolic groups are in C_reg is quoted, not formalized.

AI agents, directed by Sauers, found and formalized the argument and wrote this text. No human expert has checked this work.

Released under the Apache License 2.0.

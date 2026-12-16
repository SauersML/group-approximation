---
rg: 2
id: vogel-k-theory-of-pure-pushouts
kind: claim
title: The K-theory of a pushout of rings along pure flat embeddings splits into the Mayer--Vietoris part and a Nil part, and the Nil part is the reduced K-theory of a tensor algebra (Waldhausen, in Vogel's form)
distinct_from:
  waldhausen-hnn-vertex-higher-whitehead-injectivity: that is a consequence for Whitehead groups of HNN extensions; this is the general splitting theorem for pushouts of rings.
---

A *left-flat bimodule* is a pair `(A,S)` of a ring `A` and an `A`-bimodule `S` that is flat on the left. A ring homomorphism `A -> B` is *pure* if it is split injective as a map of `A`-bimodules. `K` is the nonconnective K-theory spectrum. There is a functor `Nil` from left-flat bimodules to spectra such that:

1. for every left-flat bimodule `(A,S)` with tensor algebra `T`, there is an equivalence `K(T) -> K(A) x Omega^-1 Nil(A,S)`; more precisely `Nil(A,S)` is the homotopy fiber of the map `Omega K(T) -> Omega K(A)` induced by `T -> A`;
2. if `C -> A` and `C -> B` are pure, `A` and `B` are flat as left `C`-modules, `R` is their pushout, and `K'(R)` is the cofiber of the difference `K(C) -> K(A) x K(B)`, then there are a left-flat bimodule `(C x C, S)` and an equivalence `K(R) -> K'(R) x Omega^-1 Nil(C x C, S)`.

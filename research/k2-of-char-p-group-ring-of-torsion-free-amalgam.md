---
rg: 2
id: k2-of-char-p-group-ring-of-torsion-free-amalgam
kind: claim
title: For the torsion-free finitely presented amalgam N and a finite field F of characteristic p, K_2(F[N]) is H_2(N;Z) plus a p-primary torsion group; so it is finitely generated up to p-primary torsion
distinct_from:
  torsion-free-fp-sofic-perfect-compression-pair: that constructs the group N; this computes the second K-group of its group ring in characteristic p up to p-primary torsion.
  crossed-product-rings-inherit-fjc-with-additive-coefficients: that is the inheritance of the Farrell--Jones conjecture for crossed products; here the conjecture is not known for the group itself, only for its vertex and edge groups.
---

Let `N = W *_(C x C) W` be the group of `torsion-free-fp-sofic-perfect-compression-pair` and `F` a finite field of characteristic `p`. Then

    K_2(F[N]) = H_2(N;Z) + T        (direct sum)

for an abelian group `T` in which every element has order a power of `p`. As `N` is finitely presented, `H_2(N;Z)` is finitely generated.

**What it rests on.** The Farrell--Jones conjecture for the torsion-free groups `C x C` and `W`, which follows from its inheritance properties (`farrell-jones-groups-inheritance`); Vogel's form of Waldhausen's theorem on the K-theory of generalized free products (`vogel-k-theory-of-pure-pushouts`), a preprint; Weibel's module
structure on the K-theory of graded rings (`weibel-witt-modules-on-graded-k-theory`). The conjecture is not known to us for `N` itself. We do not know whether `T` is `0`.

**A second way** (from two referees, not written out here). The isomorphism conjecture for homotopy K-theory passes to groups acting on trees (Bartels and Lueck, J. Pure Appl. Algebra 205 (2006)), and `K` and `KH` agree for algebras over `F_p` after `p` is inverted (Weibel). This gives the same result up to `p`-primary torsion without Vogel's preprint. We know both theorems from search extracts only.

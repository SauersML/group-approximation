---
rg: 2
id: wreath-of-hopfian-groups-can-be-non-hopfian-proof
kind: route
title: Right multiplication by a one-sided unit is a surjective endomorphism of the wreath product with nontrivial kernel
target: wreath-of-hopfian-groups-can-be-non-hopfian
requires:
  - direct-finiteness-fails-in-every-positive-char
---
Let `G` be a finitely presented torsion-free hyperbolic group and `a, b ∈ F_p[G]` with `ab = 1` and `ba ≠ 1`, from the prerequisite.

**The wreath product.** The base `⊕_G Z/p` of `Z/p ≀ G` is the additive group of `F_p[G]`, on which `G` acts by left multiplication. So `Z/p ≀ G = F_p[G] ⋊ G` with `(x, g)(y, h) = (x + gy, gh)`.

**The endomorphism** (Bradford and Fournier-Facio, arXiv:2211.01510v2, Lemma 4.1 and Theorem 4.2). Put `Φ(x, g) = (xb, g)`. It is a homomorphism: `Φ(x,g)Φ(y,h) = (xb + g(yb), gh) = ((x + gy)b, gh)`.
- It is surjective: `(xa, g) ↦ (xab, g) = (x, g)`.
- It is not injective: `1 − ba ≠ 0`, and `(1 − ba)b = b − b(ab) = 0`, so `(1 − ba, 1)` is a nontrivial element of the kernel.

So `Z/p ≀ G` is not Hopfian.

**The factors.** `Z/p` is finite, so it is Hopfian. Torsion-free hyperbolic groups are Hopfian: Z. Sela, *Endomorphisms of hyperbolic groups I: The Hopf property*, Topology 38 (1999), 301–321. ∎

**Search, 2026-12-15.** Queries: "wreath product of Hopfian groups Hopfian question Kourovka notebook 21.22 2026". Results: the paper of Bradford and Fournier-Facio, and D. Kochloukova, *Hopfian combinatorial wreath products*, arXiv:2602.19235, which treats permutational wreath
products over an abelian base; her Proposition A gives a Hopfian `B` and a non-Hopfian permutational product `(Z/m) ≀_X B`, which does not answer the questions about the standard product. The papers of Mghirbi and Douglas, of Jaikin-Zapirain (arXiv:2611.08268), of Bunina, Lee, Miasnikov and Muliarchyk (arXiv:2610.22536) and of Lee and Miasnikov (arXiv:2612.02155) do not state the consequence for wreath products. *Correction, the same day:* this search did not cover Zenodo, where the answer had been written down on 6 October 2026 (A. Kriebel, https://doi.org/10.5281/zenodo.23203143). See the claim.

---
rg: 2
id: fg-rf-kernel-split-extensions-preserve-soficity
kind: claim
title: A semidirect product with finitely generated residually finite kernel is sofic (hyperlinear) when the quotient is
distinct_from:
  sofic-semidirect-product-closure-fails: "That refutes the statement for kernels that are not finitely generated; here the kernel is finitely generated and residually finite, and the statement is true."
  amenable-quotient-preserves-metric-approximability: "That puts the hypothesis on the quotient (amenable) and none on the kernel beyond the property itself; this puts it on the kernel."
---

Let `N` be a finitely generated residually finite group, let `Q` be a group acting on `N` by automorphisms, and let
`G = N x| Q` be the semidirect product.

1. If `Q` is sofic, then `G` is sofic.
2. If `Q` is hyperlinear, then `G` is hyperlinear.

In particular this covers kernels that are finitely generated and nilpotent, polycyclic, metabelian (P. Hall), free, or
linear over a field.

**Source.** Part 1 is a case of Theorem 7 of Arzhantseva and Gal, *On approximation properties of semidirect products of
groups*, Ann. Math. Blaise Pascal 27 (2020), 125--130, https://arxiv.org/abs/1312.7682. The same argument gives part 2.

**Non-split extensions.** Theorem 1 of the same paper reduces an arbitrary extension with finitely generated residually
finite kernel to extensions with finite kernel. For a finite cyclic kernel and a sofic (hyperlinear) quotient the
non-split case is Question 4.1 of Arzhantseva--Berlai--Finn-Sell--Glebsky (https://arxiv.org/abs/1802.04688). It is not
addressed here.

**The hypotheses matter.** Without finite generation it fails for abelian kernels
(`sofic-semidirect-product-closure-fails`, `fg-nonhyperlinear-free-abelian-by-rf-kazhdan`). Without residual finiteness
part 1 fails for finitely generated solvable kernels (`fg-solvable-kernel-split-extension-can-be-nonsofic`), and part 2 fails too
(`fg-solvable-kernel-split-extension-nonhyperlinear`). These
counterexamples rest on 2026 preprints.

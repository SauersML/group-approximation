---
rg: 2
id: central-cyclic-quotient-can-destroy-soficity-citation
kind: route
title: Burton--Juschenko Theorem A for nonsoficity, de Cornulier for property (T), congruence quotients for residual finiteness
target: central-cyclic-quotient-can-destroy-soficity
requires: []
---

**By citation, with short arguments for the elementary parts.** Checked 2026-12-15.

**Nonsofic.** Peter Burton and Kate Juschenko, *The dyadic de Cornulier--Thom group is hyperlinear and nonsofic*,
arXiv:2612.02968v1, 2 December 2026, https://arxiv.org/abs/2612.02968, preprint. Section 1 defines `K_0(A)` for a commutative
ring `A` by the block matrices above, and `K = K_0(R)/z(Z)` with `R = Z[1/2]`.

> **Theorem A.** The dyadic de Cornulier--Thom group `K` is nonsofic.

The proof uses Kun's expander decomposition (arXiv:1606.04471) and a repair lemma from two 2026 preprints, Alekseev--Thom
(arXiv:2608.05362) and Kun--Thom (arXiv:2608.06222, Lemma 4.2).

**Property (T) and finite generation of `K_0(R)`.** Yves de Cornulier, *Finitely presentable, non-Hopfian groups with
Kazhdan's property (T) and infinite outer automorphism group*, Proc. Amer. Math. Soc. 135 (2007), 951--959,
https://arxiv.org/abs/math/0502140. Definition 2.4 there, with `p = 2` and block sizes `(n_1,n_2,n_3,n_4) = (1,3,3,1)`, is
the group `K_0(R)`.

> **Proposition 2.7.** The groups `Gamma` and `Gamma/Z` are finitely generated, have Property (T), and `Gamma/Z` is non-Hopfian.

The erratum, Proc. Amer. Math. Soc. 139 (2011), 383--384, concerns only finite presentability (Theorem 3.1).

**Central.** Every `g` in `K_0(R)` has first column `e_1` and last row `e_8^t`, and so has `g^-1`. So
`g E_18 g^-1 = E_18`, and `z(R)` is central. It is isomorphic to `Z[1/2]`, so `z(Z)` is infinite cyclic.

**Residually finite.** If `g != 1` in `K_0(R)`, some entry of `g - 1` is nonzero. Reduction modulo an odd prime that does not
divide its numerator is a homomorphism to a finite group that does not kill `g`.

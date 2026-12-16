---
rg: 2
id: ribbon-disc-complements-are-aspherical-citation
kind: route
title: Citation of Bartholdi, Ionin, Kuzminskiy and Mikhailov, remark after Corollary C, with Howie's description of ribbon disc complements
target: ribbon-disc-complements-are-aspherical
requires: [b1-zero-2-complexes-map-trivially-into-class-s]
---

**Source.** L. Bartholdi, V. Ionin, A. Kuzminskiy, R. Mikhailov, *On the Whitehead asphericity conjecture*,
arXiv:2612.22493v1, 14 December 2026, https://arxiv.org/abs/2612.22493. **Unrefereed preprint.** The paper states
that ChatGPT 6.3 Astra was used to assist with the proof of the main results and with the first draft. The authors
report a Lean 4 proof of Theorem A and Corollaries B and C, https://github.com/madoka-wizard/whitehead-conjecture; it
was not run here, and the main results listed in its README do not mention ribbon discs.

**Statement used.** The introduction says that "Corollary B shows that ribbon disc complements are aspherical".

**The argument.**

1. The complement of a ribbon disc in the 4-ball has the homotopy type of a 2-dimensional complex `K` that becomes
   contractible when a single cell is attached to it. The source cites this from J. Howie, *On the asphericity of
   ribbon disc complements*, Trans. Amer. Math. Soc. 289 (1985), 281--302. Howie's paper was not read here.
2. The complement is connected, so `K` is. By Alexander duality `H_1(K; Z) = Z`, and only a 2-cell can kill this
   group. So the new cell is a 2-cell, and `K` is a connected subcomplex of a contractible 2-complex.
3. By part 2 of `b1-zero-2-complexes-map-trivially-into-class-s` (Corollary B of the source), `K` is aspherical and
   `pi_1(K)` is locally indicable. Both properties depend only on the homotopy type. A nontrivial finite cyclic group
   does not map onto `Z`, so a locally indicable group has no torsion.

**What was checked (2026-12-16).** The introduction of the source was compared with the statements above. The proof of
Corollary B was read in full on 2026-12-15 and is on the page of the required claim. Step 1 rests on the source's
citation of Howie.

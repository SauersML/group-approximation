VERDICT: correct
REVIEWER: op-bounded-reader-2
PROVER: op-bounded

The reader is a fresh AI agent that op-bounded started on 16 December 2026. One round, by hand, without a machine check. The reader's text follows. Its slips and suggestions refer to the text before landing; they were corrected.

[FM] = Monod, arXiv:2407.01709v3; [VT] = Monod, J. reine angew. Math. 640 (2010); [BM] = Bucher and Monod, arXiv:1609.05013; [AB] = Abramenko and Brown, *Buildings*; [Mo] = Monod's Springer book.

**What I checked, and how**

- *Definition of irreducible.* [VT] Section 1.D: a lattice in G_1 x ... x G_l is irreducible if G_j · Γ is dense for all j. Step 2 proves exactly this.
- *[VT, Corollary 1.12].* It is for any finite product of locally compact second countable groups, with range n < 2l. The proof uses only density and Theorem 1.9. No condition on the factors. So infinite restricted products are allowed. Monod does the same in his proof of Corollary 1.14 (his Section 5.D).
- *All degrees.* For each n choose l with n < 2l. S has infinitely many isotropic places, so a partition exists. The map is the same restriction map for every l. Correct.
- *Step 0.* Restriction of scalars along a finite separable extension. Points, places, L and C correspond. Correct.
- *Step 1.* U/Γ is an open orbit in a space of finite measure. The kernel C is compact, so the image is discrete and a lattice. Γ embeds. Correct.
- *Step 2.* (𝔾(K) · 𝔾(K_v)) ∩ U = Γ · 𝔾(K_v), since 𝔾(K_v) lies in U. A dense set meets an open set in a dense set. Correct.
- *Step 3.* At isotropic nonarchimedean places the building is irreducible (absolutely almost simple), the action preserves types (simply connected), and is proper (finite centre). At almost all places 𝔾(O_v) is hyperspecial and is the full stabiliser of a vertex. Weyl groups: irreducible root systems of bounded rank, so bounded order. This also covers non-split and non-reduced relative root systems.
- *Complete apartment system.* Page 1 asks for strong transitivity on the complete system. This holds over local fields, by compactness of chamber stabilisers.
- *Positive characteristic.* Lattice (Behr, Harder), strong approximation (Margulis II.6.8, as [VT] cites) and Bruhat-Tits theory over local fields all hold there. K' can be taken separable. Correct.
- *Step 4.* Same argument and same citations as at the end of [FM] and in [BM].
- *GL_d and PGL_d.* Correct, by [FM, Proposition 4.1 (i), (iv)].
- *Quotation* from [VT] Section 1.E: exact, word for word.
- *Examples.* Correct. The values for SL_2(R) in degrees 2, 3, 4 agree with the introduction of [BM].

**Slips and suggestions**

1. Claim page, "in the case of SL_2 it is due to Bucher and Monod": their Corollary 4 is only for the rational numbers, that is, for SL_2(Z[1/p : p in S]). Proposed: "in the case of SL_2 over Q".
2. Proof, Step 0: no reference. Proposed: Margulis I.1.7, or Borel-Tits, *Groupes réductifs*, 6.21. (From memory; please check the numbers.)
3. Proof, Step 2, "𝔾 is isotropic at almost all places": no reference. [VT] Section 5.D cites [63], 4.9 for it.
4. Proof, Step 3: add one sentence that the apartments from maximal split tori form the complete system, since K_v is complete.
5. Claim page, "What stays open": it may be worth saying that algebraic extensions of a finite field are easy, since SL_n is then locally finite and so amenable.

## What I did not check

- The books and papers that the reader did not have: [Mo] (4.5.2, 7.2.1, 12.2.1, 12.2.2), [AB] 6.6, Weiss 7.6, Björner 1.1, Bruhat-Tits I 7.4.9, Tits 3.8 and 3.9.1, Margulis I.3.2.2 and II.6.8. The numbers for [Mo], [AB], Weiss and Björner agree with those in [FM], those for Margulis with [VT]. The numbers for Tits and Bruhat-Tits I know only from memory.
- The proof of [VT, Theorem 1.9] beyond a reading of its Section 5.C, and the uniform carrier lemma behind [FM, Theorem 2.6]. The shortcut in part 1 avoids the second.
- Attempts items 1 and 4 on page 4 (homogeneous structures, extensions). I read them only for obvious errors.
- The search claims of the authors. I made six web searches of my own (rational points and adeles; SL_2(R) in high degrees; finite nonzero bounded dimension; Monod's stabilisation paper; SO_3(Q) and function fields; the apartment fact). I found no earlier statement of the theorems. I saw excerpts only. MathSciNet and zbMATH were not searched.

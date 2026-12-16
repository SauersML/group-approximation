VERDICT: correct
REVIEWER: ga-trees-ref-2
PROVER: ga-trees

I tried to refute the statement from known theorems, then by computation, then by looking for a step that proves too much. All three failed.
The computations are evidence. The verdict rests on my own line-by-line check of the proof (section 4).

## 1. Conflict with known theorems: none found

What could forbid item 1. If g (horizontal, fixes a vertex of T_2) and h (vertical, fixes a vertex of T_1) both lie in N = ker h, item 1 forces some
powers of g and h to commute. So one anti-torus spanned by two elements of height zero would refute the statement.

- Caprace-Vast, arXiv 2606.03616 (text read). The definition of Gamma_A and the invertibility assumptions agree with the statement. The anti-torus of
  Theorem 1.5 is spanned by two generators v_1, v_2, of heights (1,0) and (0,1), not by elements of N. No conflict.
- Caprace, arXiv 1709.05949, Prop. 4.6 (Bondarenko-D'Angeli-Rodaro lattice, degree (6,6)). The free vertex stabilizers act on the other tree through the
  lamplighter group C_3 wr Z. This is what the proof predicts for V_1 = V_2 = Z/3: height-zero elements act by commuting translations of exponent 3.
- Caprace-Vast, arXiv 2607.14856, Theorem 6.1. For their lattices the kernels of the two tree actions are free groups Pi_1, Pi_2, and the quotient by
  Pi_1 x Pi_2 is metabelian. The one-dimensional case (m_1 = m_2 = 1) is of matrix type and has the structure the proof gives.
- Normal subgroup theorems (Burger-Mozes, Bader-Shalom) need local actions or closures that these groups do not have, because the edge directions are preserved.
- Residual finiteness (Prop. 4.17 of 1709.05949; section 5.4 and Cor. 6.4 of 1708.04590): an irreducible lattice with a non-injective projection is not
  residually finite. This is consistent, since the statement does not claim residual finiteness of Gamma. See remark R1.
- Bondarenko-Kivva, arXiv 1707.00215, Theorem 9 (main theorems read): infinite automaton group implies non-separability of the two free factors. No conflict.
- Wise's paper was not opened. His complex enters only through the Aleshin automaton in section 3.

## 2. Computations on matrix-type cases

Programs: ref2/vh.py (library, written from the statement only), t1.py to t6.py, t1lib.py. Each run took under 4 seconds. Cases: the two given ones
(Z/2 with (Z/2)^2; Z/3 with Z/3), and also Z/4 with Z/2, Z/4 with Z/4, Z/5 with Z/5, (Z/2)^2 with (Z/2)^2. Not every case is in every test.

- Completeness: all four corner maps are bijective in these cases. A Z/5 choice with singular M was rejected by the program.
- Lemma 1: checked for every single horizontal letter, on all of Up_m and Down_m, both trees, for m up to 6 (as far as |V_i|^m <= 260). D is bijective and the same
  for every letter. Additivity of D was checked on all pairs. Words follow by composition.
- Corollary 1: the whole finite permutation group of the exponent-sum-zero words was enumerated for the same m, up and down, both trees. No violation.
- Lemma 2: for up to 1200 height-zero words per case (length <= 6), window heights m = 2 and 3, both trees, all zigzag paths were followed until the finite set of
  states (height, word) closed, so the whole infinite component Y is covered. Every word that fixes one full path fixed all of Y. 0 violations.
- Conclusion inside Gamma, by normal forms: with e_i the exponent of V_i, [g^(e_2), h^(e_1)] = 1 for all 400 random height-zero pairs in each of 6 cases,
  while [g,h] was nontrivial for 220 to 355 of them. In both given cases some pair of single letters has no commuting powers up to exponent 16,
  as expected from Caprace-Vast.
- Index of K x K' in Lambda_1: 64 = 16*4 in the first given case and 81 = 9*9 in the second. The bounds |V_i|^(2n) of section 3 are attained.

## 3. Controls: can the test fail?

- Random directed complete complexes not of matrix type: Corollary 1 fails for 5 of 12 (3 states, 2 letters), 10 of 12 (4,2), 11 of 12 (3,3). Lemma 2 fails in 9 of 10.
- Aleshin automaton (Wise's complex): Corollary 1 fails in T_1 at m = 1 and in T_2 at m = 3.
- A control where the conclusion is false for certain: the automaton B_{2,2;7} of arXiv 2607.14856 (21 states, 21 letters). It maps to the affine group of F_7(t).
  I chose g and h of height zero whose images are affine maps of infinite order with different fixed points, so no powers of g and h commute, and item 1 is
  false for that directed complex. The program finds the failure of Corollary 1 there at m = 1 in both trees (3 of 21 edges fixed) and no commuting powers up
  to 12. The homomorphism was also used to check the normal-form arithmetic on 150 random products.
- Without the restriction to N: in the first given case the letter 0 of V_1 (height 1) fixes 2 of 64 up-paths of length 3. So Corollary 1 is false without h_1(g) = 0.

## 4. Reading the proof: does a step prove too much?

- Non-linear automata: the proof stops at Lemma 1. It needs one linear part D for all horizontal labels w_0. In B_{2,2;7} the maps are linear on blocks, but the linear part
  depends on the state, and the lemma is false there. The proof uses the hypothesis exactly where it must.
- Kernel of the height map: used in Corollary 1 (s = 0, so D^s = 1), and again in (O) and in "Lambda_n preserves heights". Not removable, not forgotten.
- Affine automata (constants added to the two linear maps): the proof goes through unchanged. All 8 affine versions of the first case pass. This is a true extension.
- Down_m: d - c a^{-1} b is injective because M is, and bijective because V_2 is finite. Correct.
- Symmetry (V_2,V_1,d,c,b,a): substituted into (SQ). Correct.
- Lemma 2: the cases where w is the start or the end of P are fine (R = P or R = Q). The chain of full paths exists because every edge of Y is on a full path.
- Section 3: K is exactly the stabilizer in (Lambda_n)_x of one full path. (Lambda_n)_x is free with 2n+1 vertex orbits on X_n. The orbit count gives finite index. Correct.
- Section 4: standard. The abstract of Elek-Szabo, "On sofic groups" (arXiv math/0305352), states closure under amenable extensions. The directed union step is elementary.

## 5. Flaws, all minor; none affects the truth of the claim

F1. The file for the dependency `elek-szabo-sofic-permanence` is not in the ga-trees folder or one level around it, so I could not check its wording. The theorem itself is known.
F2. The proof of Lemma 2 does not mention the degenerate cases w = start or end of P. They are harmless; half a sentence would do.
F3. The statement says Gamma "need not be residually finite". The proof gives more (R1), so this undersells the result.
F4. The literature context is incomplete. By arXiv 2607.14856, Theorem 6.1, the lattices there are (free x free)-by-metabelian, so their soficity follows at once from
    Elek-Szabo, although I found no mention of soficity in that paper. This covers the one-dimensional matrix-type members it contains. The novelty remark in
    `non-rf-irreducible-tree-lattice-is-sofic` should say so.

Remarks (not flaws).
R1. If g in N fixes a vertex x of T_2, then g^(e_2) acts trivially on Up_n(x) and Down_n(x) for all n, so by Lemma 2 on all of T_2. For g = v v'^{-1} with v, v' distinct in V_1
    this is a nontrivial element of the kernel of Gamma -> Aut(T_2). By Prop. 4.17 of 1709.05949, every irreducible member of the family is therefore not residually finite.
R2. Shorter route to item 2: let L_1, L_2 be the kernels of the actions on T_2 and T_1. They are free, L_1 x L_2 is normal in Gamma, N/(L_1 x L_2) is locally finite by R1 and
    section 3, and so Gamma/(L_1 x L_2) is (locally finite)-by-Z^2, hence amenable. One use of Elek-Szabo finishes. This agrees with the literature in F4.

## 6. Weakest point

Lemma 1, and in it the claim that the linear part D does not depend on the label of the horizontal edge crossed. Everything else is formal once Corollary 1 holds.
I checked this claim by hand and exhaustively in the cases above, and it is false in the controls where it should be false. The only outside input is Elek-Szabo.

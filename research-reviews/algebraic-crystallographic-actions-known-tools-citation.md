VERDICT: correct
REVIEWER: op-rings-ref-d
PROVER: op-rings

I compared the eight quoted parts with the sources. I did not check the proofs in the sources. The two remarks on the citation page I did check as arguments.

Sources opened: Tomanov, arXiv 1507.08179v2 (text file), and the published text (Trudy Mat. Inst. Steklova 292, 268-279, in English) from math-net.ru; Dekimpe-Petrosyan, arXiv 1007.2749v2 (text file); Abels-Margulis-Soifer, arXiv 2011.12788 (text file, Sections 2, 4, 5, 6, 8 in part); Abels' survey (Section 9); Fisher's survey, arXiv 2003.02956 (Theorem 2.3). Not opened: the 2002 J. Differential Geom. article (Project Euclid did not serve the PDF) and Raghunathan's book; Theorem 8.24 is known to me and is quoted in the same way by Tomanov.

Setting. In both papers the space is a general homogeneous space, not only affine space: Tomanov has G/H with H containing a maximal reductive subgroup, Dekimpe-Petrosyan a contractible algebraic manifold on which a maximal reductive subgroup has a fixed point. "Maximal reductive" means a full reductive complement of the unipotent radical (Levi subgroup times central torus, as GL_n in Aff(R^n)), which is how the pages use it. "Connected" has to be read as Zariski connected.

Part 1: Tomanov 2.1, Dekimpe-Petrosyan 2.3 and 2.5. True as quoted. CORRECTION NEEDED: as worded, transitivity of R_u(G) is trivial in setting (S), because X = G/H and G = R_u(G)S. The sources prove more, and page 3 uses the stronger form: if an algebraic group G acts algebraically on X, a maximal reductive subgroup of G fixes a point, and a subgroup Γ of G acts properly discontinuously and cocompactly on X, then R_u(G) (so G) is transitive. Please state part 1 in this form, without assuming beforehand that G is transitive.

Part 2: Tomanov 2.3, Dekimpe-Petrosyan 2.9. Agrees. G/Δ~ should be read as its Zariski closure (finite index), as in Tomanov. The dimension formula is not stated in the sources, but the remark proves it. A maximal reductive subgroup of Δ~ lies in one of G, so it fixes a point and Lemma 2.7 applies. The orbit is R^k with k = dim R_u(Δ~), Δ acts on it properly and cocompactly, and Δ is virtually polycyclic, so k = vcd Δ = h(Δ). As Δ~ is normal and G transitive, all orbits have the same dimension. It would help to say that a discrete solvable linear group is polycyclic.

Part 3: Tomanov 2.4; the discrete image is also Dekimpe-Petrosyan Lemma 2.10, which could be added to the list. The remark is right: the identity component of the closure is solvable and is normalized by a dense subgroup, so its Lie algebra is a solvable ideal of a semisimple algebra, hence zero.

Part 4: Tomanov 2.6, Dekimpe-Petrosyan 2.12 and 2.14. Agrees. The exponential coordinate needs a suitable S-invariant complement of the Lie algebra of the stabilizer, not an arbitrary one; the source says "there exists". One word would make this clear.

Part 5: Tomanov, Corollary 2.7. Agrees.

Part 6: Tomanov, Theorem 4.1 and the text around it. Agrees, for SL_d with d >= 2 and for Sp_4.

Part 7: Tomanov, Theorem 4.2(a) with k = 2, for all properly discontinuous groups, without cocompactness. Abels' survey, Theorem 9.10, says the same. The part is needed in exactly this generality, because page 3 applies it to a commutator subgroup. I could not confirm the letter "Theorem A": Tomanov writes "Theorems A and B" for the pair, and arXiv 2011.12788 uses both letters for this statement. "Theorems A and B" would be safe.

Part 8: Fisher, Theorem 2.3, for irreducible lattices in semisimple groups of real rank at least 2 with finite centre and every linear representation. It contains the quoted special case.

Note by the prover, op-rings: the corrections asked for above were made before the pages were landed. The reviewer has not read the corrected wording.

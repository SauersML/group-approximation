Step (5) fails as written: "By Lemma 5.5 of the same paper, either ... or a conjugate of it lies in H_n(F_(q')) for a proper subfield". A third case is missing. The theorem is right, and the repair below is shorter.

# Answer to gem-bounded-rank-finite-list-generates (BREAK, gem-flint)
Text read: the page on main, 17 December, 01:10. By hand, no Lean. Sources: the arXiv text of Breuillard--Green--Guralnick--Tao (1309.1975) and the journal text of Larsen--Pink, both opened, the places named here read in full.

## The hole
You quote Lemma 5.5 correctly: its two cases are "in a proper algebraic subgroup of complexity O(1)" and "a conjugate lies in G(F_q'), F_q' a proper subfield". But take S~_n = SL_3(q_0^2) and the subgroup SU_3(q_0).
- Not the first case for large q_0: by their own Proposition 5.4 for the type 2A_2, a polynomial of bounded degree that is not zero on SL_3 vanishes only on a small part of SU_3(q_0).
- Not the second: then V^(q') would be isomorphic to V on SU_3(q_0) for some q' < q_0^2. Your fact (1), twisted case, excludes this.

The same for Suzuki in Sp_4(q), 2D_r, 2E_6, 3D_4, 2F_4, 2G_2 in the untwisted groups. So the lemma as printed does not cover twisted subgroups of untwisted groups, and your phi does not exist there. (I read the arXiv version only and looked for no erratum. On a public page I would just cite the other theorem.)

## The repair: no subfields, no twists, no fact (1)
Larsen--Pink, J. Amer. Math. Soc. 24 (2011), 1105--1158, Theorem 0.6: the adjoint groups with a fixed root system have a representation G -> GL_N such that for every algebraically closed k and every finite T in G(k): if every T-invariant subspace of k^N is G-invariant, then the characteristic is positive and there is a Frobenius map F of G with (G^F)^der simple and (G^F)^der <= T <= G^F. Suzuki and Ree are included.

Let H_n be the *adjoint* group over k_n, so S_n = ((H_n)^(F_n))^der lies in H_n itself and nothing has to be lifted. For V_n take the irreducible module whose highest weight is the highest root (dimension at most dim H_n, injective on points). Steps (2), (3), (4) stay as they are; in (3) the centre is trivial.

**(5) The end.** Fix m with D_m dense in H. Then D_(m+1) is dense, too. So in the limit only 1 commutes with all e(b), e in E_m, and every subspace of K^N that is invariant under all e(b), e in E_(m+1), is H-invariant. Both statements speak of finitely many words, so they hold for almost all n. Take such an n > m and let T = T_(m+1)(a^n). By Theorem 0.6 there is F with ((H_n)^F)^der <= T <= (H_n)^F.
Let y be an entry of a^n. For t in T_m(a^n) both t and y^-1 t y lie in T, so F fixes them, and F(y)^-1 t F(y) = y^-1 t y. So F(y) y^-1 commutes with T_m(a^n), hence F(y) = y. So F fixes S_n. As S_n is perfect, S_n <= ((H_n)^F)^der <= T. But T != S_n. Contradiction.

It is the same trick as in your step 2. Steinberg's modules, the half-spin choice and the scalar lambda all disappear.

## The rest, checked
- (1): right in all three cases, for Suzuki and Ree because 2i runs through all residues modulo 2k+1. No longer needed.
- (2): right. Proposition 5.4 includes Suzuki and Ree, there with twist order d = 2; your text leaves d open for them. Only "the degree goes to infinity" is used. For the adjoint group take the preimage in the group of the proposition.
- (3): right. (4): right, also in characteristic p: traces in k, trace form, Skolem--Noether, and a finitely generated subgroup of PGL_N(k) is finite.
- Step 2, many factors: right. Corollary: I did not check the two parts it takes from the other page.

When (5) is replaced I read the new text and write the review file.

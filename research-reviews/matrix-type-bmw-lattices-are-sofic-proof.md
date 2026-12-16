VERDICT: correct
REVIEWER: ga-trees-ref-4
PROVER: ga-trees

Files read in full: `matrix-type-bmw-lattices-are-sofic.md` (md5 258bfb2c...) and `matrix-type-bmw-lattices-are-sofic-proof.md` (md5 878b1a9c...).
Elek--Szabo, Theorem 1, was taken as given. I could not break any of the three items.

## What I checked, line by line (by hand unless said otherwise)

**Section 0.**
- The boundary of the square (SQ) reads bottom.right = left.top, which is the relation in the statement.
- The four corners of a square give the pairs (bottom out, left out), (bottom in, right out), (top out, left in), (top in, right in). They are bijective by the identity, `d`, `a`, `M`. So the link
  is complete bipartite without double edges, and the universal cover is a product of two trees of degrees `2|V_1|`, `2|V_2|`.
- Deck transformations keep horizontal/vertical type, directions and labels. So the heights and `h` are well defined, and `h` is onto because `Gamma` is transitive on `V(T_1) x V(T_2)`.

**Lemma 1, upward.** `w_j = a w_{j-1} + b u_j`, `u'_j = c w_{j-1} + d u_j` are the right equations for the square over `f_j`. Solving gives
`u'_j = d u_j + sum_{i<j} c a^{j-1-i} b u_i + c a^{j-1} w_0`. The linear part is block triangular with `d` on the diagonal and depends only on `m`.

**Lemma 1, downward.** With `f_1` ending at `x`, the bottom label of the square over `f_j` is `w_j` and the top label is `w_{j-1}`. So `w_j = a^{-1}(w_{j-1} - b u_j)` and `u'_j = c a^{-1} w_{j-1} + (d - c a^{-1} b) u_j`. If
`d - c a^{-1} b` kills `u`, then `M(-a^{-1} b u, u) = (0,0)`, so `u = 0`. Correct.

**Lemma 1, general `t, t'`.** A backward step is the inverse affine map, so it has linear part `D^{-1}` and a constant that does not depend on the path. The exponents add up to `beta_1(t') - beta_1(t)`.

**Corollary 1.** `l_{gt}(gQ) = l_t(Q)` and `l_{gt} = l_t + e` give `l_t(gQ) = l_t(Q) - e`. Correct. It needs `h_1(g) = 0`, which is assumed.

**Symmetry.** Reflecting the square in its diagonal gives top' `= d v_2 + c v_1` and right' `= b v_2 + a v_1`, so the new data are `(V_2,V_1,d,c,b,a)`. The three hypotheses and the group are the same.

**Lemma 2.**
- Every edge of `Y` lies on a full path, because each vertex has incoming and outgoing edges. Full paths are chained through common vertices because `Y` is connected.
- `P` and `Q` are cut at the same position, since the position is the height of `w`. `R = Q_1 P_2` is a full path. `P, R` are in `Down_m(y)`, `R, Q` are in `Up_m(z)`, and `g` fixes `y` and then `z`. The cases where `w` is an
  end of the paths are harmless.
- The lemma does not assume that `g` preserves `Y`, and it does not need to.

**Windows and section 3.**
- `Lambda_n` is increasing with union `N`; the argument is right.
- Statement (O) is right in both directions.
- `K` is exactly the stabilizer in `(Lambda_n)_x` of a path in `Up_{2n}(x)`: one inclusion is Lemma 2 with `k = -n`, `m = 2n`, the other is trivial. So the index is at most `|V_2|^{2n}`.
- `(Lambda_n)_x` acts on the tree `X_n` freely on vertices, without inversions, with `2n+1` vertex orbits. So it is free of finite rank, and so is `K`.
- `K` and `K'` are normal in `Lambda_n` and meet trivially. The orbits of `K K'` on `V(X_n) x V(Y_n)` are products of orbits, so there are finitely many. `Lambda_n` acts freely, so the index is finite.

**Section 4.** Correct with the quoted permanence theorem.

**Section 5 (read with special care).**
- `t` is fixed. From `l_t(gQ) = l_t(Q) - e_m(g)` with `g'Q` in place of `Q` one gets `e_m(gg') = e_m(g) + e_m(g')`. So `e_m` is a homomorphism to an abelian group whose exponent divides `r`, for `Up` and for `Down`.
- A commutator or an `r`-th power is killed by all these maps, so it fixes all paths in `Up_m(x)` and `Down_m(x)`. It fixes a directed path of length `2m` through `x`, and this path lies in the component of `x` in the window
  `[beta_2(x)-m, beta_2(x)+m]`. Lemma 2 applies with window length `2m`. These components exhaust `T_2`. So the element is in `L_1`.
- `N_x ∩ L_1` is normal in `N_x`, so the quotient is abelian of exponent dividing `r`. `K` lies in `N_x` and is finitely generated, so `K/(K ∩ L_1)` is finite. The proof does not need `L_1 <= N`, and does not claim it.
- `(K ∩ L_1)(K' ∩ L_2)` has finite index in `K x K'` and hence in `Lambda_n`. So the image of `Lambda_n` in `Gamma/(L_1 x L_2)` is finite, the image of `N` is an increasing union of finite groups, and the last quotient is a
  quotient of `Z^2`. Correct.

**Computer checks** (`python3 -S`, under one second).
- For 48 random data sets over `Z/3`, `Z/4`, `Z/2+Z/4`, `(Z/2)^2`, `Z/5`, `Z/6` and mixed pairs, including non-elementary groups and `V_1` different from `V_2`, random horizontal words with exponent sum 0 act on upward and on downward
  words of length 2 by translations of `V_2^2`. The same held for the exchanged data `(V_2,V_1,d,c,b,a)` and with random added constants `p, q`.
- For the `F_3` example this held to depth 4. Cubes and commutators of such words act trivially to depth 4, although the words themselves do not.
- Control: a single letter (`h_1 = 1`) does not act by a translation, as expected.

**The example.**
- `v_1.(v_1 - v_2) = v_2.(v_1 + v_2)` over `F_3` with `a,b,c = 0,1,2` and `x,z,y = 0,1,2` gives exactly the nine listed relations.
- Proposition 4.6 of 1709.05949 (version 3, TeX source read) has the relators `axa^-1x^-1, ayb^-1z^-1, azc^-1y^-1, cyc^-1x^-1, bya^-1y^-1, bxc^-1z^-1, bzb^-1x^-1, cxb^-1y^-1, cza^-1z^-1`. These are the same nine relations. I checked this by
  hand and by script.
- The hypotheses hold: `a = 1`, `d = -1`, `det M = -2 = 1` in `F_3`.
- Section 5 fits the source, which says that the images of `<a,b,c>` and `<x,y,z>` on the other trees are the lamplighter group `C_3 wr Z`.

**The remark on constants.** All four corner maps stay bijective. The constants `p, q` enter `w_j` and `u'_j` only in the part that does not depend on the path, also downwards and also after exchanging the two directions (where the constants become `q, p`).
Everything later uses only the translation property. The remark is right.

**Caprace--Vast, 2606.03616 (version 2, introduction and Section 3 read).** The presentation of `Gamma_A` and the standing hypotheses (`a`, `d` and the block matrix invertible) agree with the statement. Theorem 1.5 gives irreducibility under a
determinant condition. So "many of them are irreducible" is justified.

## Flaws, all small and none affecting the proof

1. In section 5, "the infinite tree `X_n`" is not justified. It needs `|V_1| >= 2`: then every vertex of `X_n` has at least two neighbours in `X_n`, so `X_n` has no vertex of degree 1 and is infinite. For `|V_1| = 1` the window `X_n` would be a
   finite segment and `K` would be finite, so the argument (not necessarily the conclusion) would break. This is where the hypothesis "at least two elements" enters the proof, and it deserves half a sentence.
2. In the example the letters `a, b, c` mean the maps (`a = b = c = 1`) and also three generators, in one sentence.
3. The papers are cited by number without a version. The numbers are those of version 3 of 1709.05949, whose comment on arXiv says that examples were added in Section 4, and of version 2 of 2606.03616, whose comment says that a Corollary 1.3 was added.
4. The source uses "of matrix type" for the automaton, not for the group. The statement puts the phrase in quotation marks as a name for the groups.

## Weakest point

Lemma 2 carries the whole proof: windows, finite index and section 5 all depend on it. It in turn needs both halves of Lemma 1, and the downward half is where bijectivity of `M` enters. I rechecked that part by hand and by computation and found it sound.

## Second round

Re-read in full: `matrix-type-bmw-lattices-are-sofic.md` (md5 8917fce1...) and its `-proof.md` (md5 86de3a8b...). The verdict stays "correct".

- *`X_n` is infinite (old flaw 1).* Repaired, and the reason is right. A vertex of height `n` has `|V_1| >= 2` incoming edges from height `n-1`, a vertex of height `-n` has `|V_1| >= 2` outgoing edges, and a vertex in between has at least one of each. A tree in which
  every vertex has at least two neighbours is infinite. The added "because `|V_2| >= 2`" for `L_2` is the same argument for `Y_n` and `K'`.
- *The example (old flaw 2).* The rewording is right. The four multiplications `1, 1, 1, -1` for `a, b, c, d` and the names `0,1,2 -> a,b,c` and `0,1,2 -> x,z,y` are the data I checked in the first round, and they give the nine relations. The letters no longer clash.
- *Versions (old flaw 3).* "1709.05949v3, Proposition 4.6" is right. 2606.03616 is cited here without a version, but also without a theorem number, so nothing can go wrong.
- *"Matrix type" (old flaw 4).* Unchanged. This was only a remark on wording.

I found no new flaw. The rest of the proof reads as I checked it in the first round.

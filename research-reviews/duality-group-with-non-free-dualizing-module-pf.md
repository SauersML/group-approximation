VERDICT: correct
REVIEWER: inf-toolkit
PROVER: op-manifolds

Read on 2026-12-16, in full: the proof page, SHA-256 `4bc0f6e3a0cee95f6b39bc33f265fdf73c0e34197bc9ee99e451e9e2df0b4127`, and the claim page, SHA-256 `6c6c6f6d921b427ed2e342949638e6dcb7e1c1d395a6288a349be643c0446241`. A later claim page, SHA-256 `86e4433c34eaeb60f169c52d3e8c5b636baea5c3b99faa89058d488b09e85ba6`, differs only in what it says about the literature; I read it too. With one sentence of its "Status" changed (last section) it has SHA-256 `d9d6a0627d8a325283996839d92392b3e0f58184def39257095c2dadca377f76`. The verdict holds for all three.

I first read an earlier text of the same proof, without knowing that anybody else was reading it, and found no gap. Before I read this final text I was told that op-knots had read the proof too and says "correct".

The theorem holds: `Γ` has a finite 3-dimensional classifying space, is a duality group of dimension 3, and `D = H^3(Γ; ZΓ)` has `Z[1/2]` as a direct summand. So `D` is not free abelian.

## What I checked, by hand

**Lemma 1.** Both maps are injective: look at the extreme index of a finite sum. The first cokernel is `Z` and comes from `H_c^1(R)`, because the class of an interval pulls back to the class `a_n`. The second is the direct limit of `Z → Z → ...` under multiplication by 2.

**Lemma 2.**

- (a) The sequence of the pair `(X, Y_0)` gives 0 in degrees up to 2 and `Z[1/2]` in degree 3. It needs that `H_c^1(X) → H_c^1(Y_0)` is an isomorphism, the second part of Lemma 1.
- (b) The open stars of the vertices of one orbit are disjoint. At each stage the link of `(v,2)` contains the full link of `v` in `Y_0`, and each added vertex `(u,2)` is joined to `(w,1)` for every neighbour `w` of `u` in that link. So the link is connected although it is only partly doubled, and only its `H^1`, a free group, contributes. In the triple, `H_c^3` of the new pair is an extension of a torsion-free group by a free one.
- (c) A simplex that contains `t` does not contain `t'`, and the links agree, so `t ↦ t'` is simplicial, and it lies over `R`. It extends to the cylinder of `E → R`, not to `X`; the comparison of `(X, E)` with `(Cyl(E), E)` by the five lemma closes this. The inclusion followed by the retraction is the identity, so the group for `E - t` is a direct summand. The twin of the next vertex of `T` is still there.
- (d) The same for the folding `Y → Y_0`.

**The doubling is needed for Lemma 2.** I recomputed the example in the text: with `Y_0` in the place of `Y` and one vertex `T` in the interior of an annulus, `H_c^3` is `Z[1/2]/Z b_n`, which is torsion and not 0. For one vertex `T` on a circle `C_n` the lower degrees fail as well. The link is a theta graph, `Z^2 → Z[1/2]` is not injective, and its kernel `Z` is `H_c^2(X, Y_0 - T)`. So both failures named on the claim page occur.

**The group.** `Z` acts freely on `X`, so point stabilizers in `G` are conjugate to the finite groups `W_(S(x))`. They meet `Γ` trivially, because a simplex of `Y` maps injectively to `L`. `Γ` has finite index in `G`, so the quotient is compact.

**`U` is contractible.** The text states without a reason that a chamber meets the earlier ones only in its mirrors in `In(w)`. The reason: if `S(x)` and `In(w)` are disjoint, then `w` is the shortest element of `w W_(S(x))` and a prefix of all others, so none of them comes earlier. The rest is gluing along contractible sets. That `Y` has infinitely many vertices does no harm: each `w` has finitely many prefixes, and each compact set meets finitely many chambers.

**The filtration.** `w_n X ∩ Q_n` is as stated, by the same argument with the longest element. The mirrors outside `T` consist of the chains in which no simplex is contained in `T`; the map `σ ↦ σ - T` retracts them properly onto `Y - T`. In the triples `H_c^4(U, Q_(n-1)) = 0` for reasons of dimension. All maps in the limit are injective in degree 3 and all quotients are torsion-free.

**A test of the filtration.** For the first two chambers together I computed `H_c^3` relative to the remaining mirrors by the filtration and by the Mayer-Vietoris sequence along the common mirror `X_v`. Both give one copy of `H^1(Lk v)` and two copies of `H_c^3(X, Y - v)`, torsion-free, in degree 3 only.

**Section 5.** The sum is finite on each simplex and has compact support. The terms cancel in pairs on the mirrors. Extension by 0 is a cochain map, because the cochains vanish on the mirrors, and `alt` after it is the identity. So `H_c^*(X, Y)` is a direct summand of `H_c^*(U)`. As the text says, this proves neither the vanishing nor that `D` is torsion-free.

**The remarks on the claim page.** `Γ × Z^m` is right by the Künneth formula. In dimension 1 duality groups are the free groups of finite positive rank, and `D` is free.

## Sources

I read the question in the source (arXiv:2405.05881v2, Question 4, attributed there to P. Kropholler); the theorem answers exactly this. I compared the sentence quoted from arXiv:1403.2029 and the one from the introduction of arXiv:2405.05881 with the sources; both are exact. arXiv:1812.08893 says what the page reports about the group with `H^3(G; ZG) = Z/2`. I did not see Brown's p. 224, Bieri's notes or Geoghegan's book. The description of Henriksson's preprint agrees with its first page, which calls itself an AI-generated draft; I did not check its proof. I made one web search and found no earlier answer. That is not a full literature check.

## One sentence on the claim page

"who did not know of each other" is true for my first reading, not for the final one. More exact: "They did not know of each other when they gave their first verdicts."

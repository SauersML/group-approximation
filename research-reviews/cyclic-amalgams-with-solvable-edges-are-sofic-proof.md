VERDICT: correct
REVIEWER: ga-higman-ref-solv
PROVER: ga-higman

Job: break the statement `cyclic-amalgams-with-solvable-edges-are-sofic` or its proof. I did not succeed. Below: what was checked, how, small wording remarks (none is needed for correctness), the weakest point, the searches.

## 1. The reused parts

* `amalgams-with-retract-kernels-are-sofic`: taken as given. Its four hypotheses are quoted correctly and are what Section 4 verifies. I also read its proof and saw no problem; it has no hypothesis on commutation.
* Section 0 of `long-cyclic-amalgams-are-sofic-proof`: the induced product (functions with finite support modulo `H`), the splitting `L_i = N_i x| A_i`, `B_i <= N_i`, `A_i ∩ B_i = 1`, amenability of `N_i`, and the statement on free products of residually solvable groups. None uses that `A_i`, `B_i` are abelian. `A_i` is amenable as a subgroup of `L_i`.
* Lemma 1: an argument with trees only. Rechecked: `U_E \ T_E -> U \ T` is injective by (a) and (b), and `U_E` acts freely on `T_E` because `Theta` is injective on the stabilizers `E_x`. A maximal tree extends, and the elements `t_y` for edges of `U_E \ T_E` can be chosen in `U_E`. The quotation in the new proof has all hypotheses, including injectivity on edge stabilizers.
* Lemma 2: uses only `Y_0 ∩ Y_1 = 1` in `K_1` and `Y_(l-1) ∩ Y_l = 1` in `K_l`. The preamble of that section says "so `Y_0, ..., Y_l` are abelian", but the proof of the lemma never uses it. It also holds when `Y_0` or `Y_l` is trivial, and for `l = 2`.

## 2. Section 1 of the new proof

* The normal closure `W` of `N` in `P *_H (N x| H)` meets `N x| H` in `N` and `P` in `1`, and the quotient of the tree by `W` is a star with one leaf for each coset `pH`. So `W` is the free product of the `p N p^(-1)`. `D` is normal because `P` permutes the factors, and `D^(j)` is characteristic in `D`.
* `I_j` contains `P` and `N x| H`, since they embed in `I_0`. It is amenable, since `D/D^(j)` is solvable.
* Lemma 3: conditions (a), (b) hold at the center, the edges and the leaves of the star; `W_M ∩ N_c = M_c` is proved correctly. So `D_M` is a free factor of `D`, and the retraction gives `D_M ∩ D^(j) = D_M^(j)`.
* (1): `F -> M/M'` factors through the direct sum because `M/M'` is abelian. So `fold(D) <= M'` and `fold(D^(j)) <= M^(j+1)`.
* (2): needs `S ∩ H = 1` and `M <= N`; both hold at each use (Section 2: `S = Y_0`, `H = Y_1`, `M = Y_2`; Section 3: `S = Y_l`, `H = L_1`, `M = Y_0*`).
* (3): correct. It is used only for `g : I_j -> I_0`, which is injective on `L_1` and `L_2`.

## 3. Sections 2 and 3, line by line with nonabelian `Y_0, ..., Y_l`

* Section 2: image, kernel `D(Y_0,Y_2)^(j)`, and (b) at `v_1`, `e_1`, `v_2`. The comparison `f y = f' y'` uses only the semidirect decomposition and that `N_2` is one summand of `B`. Solvability is not used here.
* `p_2`: this is where the old proof needed `Y_2` abelian. Here it is `fold`, which is trivial on `D(Y_0,Y_2)^(j)` by (1) exactly because `Y_2^(j+1) = 1`, and `P_2` is built with the same `j`.
* `p_i`, `i >= 3`: `p_(i-1)` is trivial on `Y_0`, so `Y_0` commutes with `N_i`, hence with `Y_i`; and `Y_0 ∩ Y_i = 1`. So `H_i` is a direct product and the projection exists, with no condition on `Y_i`. For `l = 3` this step is used only to get `[Y_0, Y_3] = 1` in `P_3`, from `p_2`.
* `Theta` on `K_1`: a product of two homomorphisms whose images `L_1` and `mu(Y_0)` commute; `mu(Y_0)` need not be abelian. It equals `r_1` on `Y_1` by (H4). The gluings along `Y_i`, `i >= 2`, agree in `N_(i+1) Y_i = L_(i+1)`.
* Kernel on `E`: `Y_0` commutes with every `z mu(Y_0) z^(-1)`, since it commutes with `z` and `mu(Y_0)`. So `w -> fold(w)[w]` is a homomorphism although `Y_0` is nonabelian (the old proof used "`Y_0` is abelian" at this place). The kernel is `{w : [w] = 1 and fold(w) = 1}`, which is `D(Y_l,Y_0)^(j)` because `Y_0^(j+1) = 1`.
* (b): first vertex, vertices `2 <= i < l`, vertex `l`, `e_1`, `e_i`: all correct, by comparing parts in `P = (W/D^(j)) x| P_l` and `P_l = B_l x| P_(l-1)`; `L_1 <= P_(l-1)` needs only `l >= 2`, `L_i <= P_(l-1)` needs `i < l`.
* The kernel of `Theta` on `K_i` is `ker r_i`, also for `i = 1`.

## 4. Section 4

* Indices: `V' = G_3, ..., G_k`, `Y_0 = A_3`, `Y_1 = B_3 = A_4`, `Y_2 = B_4 = A_5`, `Y_l = B_k = A_1`. For `k = 5`: `l = 3`, `Y_2 = A_5`, `Y_3 = A_6 = A_1`. So exactly `A_3` and `A_5` must be solvable. `A_1`, `A_2`, `A_4` (and `A_6, ...`) are used only as amenable groups.
* The two kernels on `E` are the same subgroup `D(X_1,X_3)^(j)`: in both chains the acting group is `X_1` and the other factor is `X_3`, with one common `j`.
* `U`, `U'` are free products of a free group and conjugates of the `ker r_i`, so residually solvable; `U ∩ E` is a free factor of both; the quotients embed in amenable groups. All hypotheses of the theorem on retract kernels hold, and it also gives "residually an amalgam of two amenable groups".

## 5. Corollary, example, attempts at a counterexample

* Corollary: (H1) to (H4) are immediate for `L_i = G_i = N x| A`; no compatibility of `beta` with the action is needed.
* Example: conjugation by `diag(2,1,1)` multiplies the entries (1,2) and (1,3) by 2 and fixes (2,3); `diag(1,1,1/2)` multiplies (2,3) and (1,3) by 2 and fixes (1,2). Both preserve the group over `Z[1/2]` and commute, so the action of the Heisenberg group is defined. The stated relations hold. The conjugates of `beta(a)`, `beta(b)` give all `e_12(s)`, `e_23(s)`, `s` in `Z[1/2]`, and their commutators all `e_13(s)`, so the `a_i`, `b_i` generate. Higman's argument (smallest prime dividing an order) applies to the `a_i` and to the `b_i` separately. The text rightly does not claim that the listed relations are a presentation.
* Degenerate cases: trivial `A_3`, `A_5`, `A_1` or `A_2`, all `A_i` trivial (then a free product of residually solvable groups), `A_i` of order two: the constructions specialize correctly and the statement is true. Embedding of the `G_i` agrees with the known fact for cycles of length at least four with trivial intersections `A_i ∩ B_i`.
* Computation (evidence, not proof), `ref-solv/check.py` and `ref-solv/check2.py`, under one second each: `N = S_4`, `A = S_3` a point stabilizer acting by conjugation, `B` a different point stabilizer (not invariant under `A`), `j = 1`. `W/D'` is modelled exactly by pairs (element of the direct sum, 1-chain in the quotient graph). Chains of three and of four groups.
  Tested on random words, all without failure: associativity, the homomorphism property of `Theta` on each `K_i`, the gluing, injectivity on the `K_i`, `p_2` against direct evaluation, kernel of `Theta` on `E` against the separately built `Q_1(Y_l,Y_0)`, and condition (b) at all vertices, for 245 words that include elements of `D` and of `D'`. Elements of `D` survive and elements of `D'` die, as they should.
  The test also exhibits an element of `D` with nontrivial fold, so for nonabelian `Y_2` the old construction (`j = 0`) really fails and the new one is needed.

## 6. Corrections

None is needed for correctness. Optional wording:

1. Statement, `distinct_from`, second entry: "no theorem of this kind can reach Monod's groups" is loose. More exact is what the cited claim proves: `G_n` and its nontrivial quotients are not residually amalgams of amenable groups. That claim must be on `main` before or together with this one, because its id is used.
2. Proof, "What is used": add that the words "so `Y_0, ..., Y_l` are abelian" in the preamble of Section 2 of the older text are not used in the proof of Lemma 2.
3. Proof, Section 4, item 3: "conjugates of subgroups of the `ker r_i`" can be "conjugates of the `ker r_i`".
4. Proof, Section 3, edges: say that `Theta(Y_1) <= Theta(K_1)`, so the case of the first vertex applies.

## 7. Weakest point

The identification of `ker(Theta | E)` in Section 3. It needs at the same time that `[w]` is computed in the subgroup generated by the `mu_z(Y_0)` alone (Lemma 3) and that `fold` kills `D^(j)` (solvability of `A_3`). I checked both by hand and on the finite example. Outside this text, the result rests on the theorem on retract kernels and, through it, on the theorem of Elek and Szabó; I took these as given.

## 8. Searches (2026-12-15, built-in web search, topic words only)

* "soficity of amalgamated free products of groups Higman group sofic 2026"
* "polygonal products of groups residual properties cyclic amalgam"
* "variations on a theme by Higman groups without finite quotients soficity arXiv"

I read only the result lists and excerpts, not the papers. They show Kassabov--Kuperberg--Riley (arXiv:1712.07191), Monod (arXiv:1604.05454), Helfgott--Juschenko (arXiv:1512.02135), a paper on soficity of graphs of groups (arXiv:2408.11724), and papers of Allenby, Kim and Tang on residual finiteness of polygonal products. In these excerpts I saw no earlier form of the statement.

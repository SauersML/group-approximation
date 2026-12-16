VERDICT: correct
REVIEWER: ga-higman-ref-lines2
PROVER: ga-higman

# Scope and method

I read only the four files (two statements, two proofs). Every sentence of both proofs was re-derived by hand.
In addition three small exact computations were run (scripts next to this report):

* `lines2_test.py`: exact model (rational arithmetic, no truncation) of P_2, P_3, P_4 and P for BS(1,2)-chains of length 2, 3, 4.
* `lines2_lemma1.py`: finite model of the chain of two groups with G = D_4, for Lemma 1 and condition (b).
* `lines2_k4.py`: checks for the k = 4 obstruction in point 6.

These are tests on samples, not proofs. The verdict rests on the hand derivations.

Not checked: the literature remarks in the statement file (what Kassabov-Kuperberg-Riley prove, that the case of
four copies of BS(1,2) is open, that no earlier proof exists). The proofs do not use them.

# Theorem 1 (amalgams with retract kernels), line by line

* Step 1. R <= U gives R^(n) <= U^(n) ∩ E. If x is in U^(n) ∩ E then x is in U ∩ E = R, so x = r(x) is in
  r(U^(n)) <= R^(n). Follows.
* Step 2. U^(n) is characteristic in U, so normal in V. V/U^(n) is (solvable)-by-(amenable). R is normal in E because U is
  normal in V. The kernel of E -> V/U^(n) is U^(n) ∩ E = R^(n), so E/R^(n) embeds on the V side; the same with r' on the V' side,
  and it is the same subgroup R^(n) because U ∩ E = U' ∩ E. So Gamma_n is a true amalgam and pi_n is well defined and onto. Follows.
* Step 3. Let v be in V, v not in E, v in E U^(n) for all n. v = e u; u is not in E; u = e^(-1) v is in E U^(n) for all n.
  u = e_n u_n gives e_n = u u_n^(-1) in U ∩ E = R, hence r(u) = e_n r(u_n) and r(u)^(-1) u = r(u_n)^(-1) u_n, which lies in U^(n).
  Intersecting over n: u = r(u) is in R. Contradiction. Follows. The sets decrease, so "for all large n" is right.
* Step 4. An element of a vertex group survives by residual solvability (this includes elements of E). For a reduced word of
  length s >= 2 only finitely many letters occur, and the image of a letter g_j is in E/R^(n) exactly when g_j is in E U^(n). So
  the image is reduced of length s >= 2 and nontrivial by the normal form theorem. Follows.
* Step 5. For finite F, pi_n is injective on F for large n, and F can contain any ball. Approximations of the image are
  approximations of Gamma on F. Follows.

# Theorem 2 (long cyclic amalgams), line by line

**Section 0.**
* f_n(h h') = h'^(-1).f_n(h), so f_n is in B. (h f_n)(h') = f_n(h^(-1) h') = h'^(-1).(h.n), so h f_n h^(-1) = f_(h.n). (I1), (I2),
  (I3) follow: p N p^(-1) is the set of functions supported on pH.
* L_i = N_i x| A_i because r_i restricted to A_i splits rho_i. B_i <= N_i is (H4). If g is in A_i ∩ B_i (in G_i), then r_i(g) = 1 and
  injectivity on A_i gives g = 1.
* Free products of residually solvable groups: the map to the direct sum of the P_i/P_i^(n) has target of derived length <= n, its
  kernel D meets conjugates of factors trivially, so D is free. Derived subgroups of D then have trivial intersection. Follows.

**Section 1.** See point 3.

**Section 2 (Lemma 2).** pi ∩ y pi is a subtree containing v_1; if it were larger it would contain an edge at v_1, but
e_1 and y e_1 differ since y is not in Y_1. So it is {v_1}; the same at v_l with Y_l ∩ Y_(l-1) = 1. For a reduced word of length s the
s + 1 translates form a geodesic of length (s+1)(l-1), which needs l >= 2. A cell of pi fixed by g lies in pi ∩ g pi, so
s = 1 and it is the common end. Follows. Reducing (b) to cells of pi by conjugation with elements of E is right, since both sides
of (b) are conjugated by Theta(g).

**Section 3.** Theta is well defined, since r_1 and r_2 agree on Y_1 after the identification and the copy of Y_1 in L_2 = N_2 Y_1 is the one in P_1.
Q_2 and the three cases of (b) re-derived:
* v_1: trivial B-part leaves Y_0.
* e_1: contained in Y_0 ∩ Y_1 = 1.
* v_2: P-parts give y = y' in Y_0 ∩ Y_1 = 1, and then f lies in the summand of the coset Y_1, where Q_2 has only Y_2.

**Section 4.** See point 4.

**Section 5.** See points 2 and 5. Items 1, 3, 4 follow: V/U is Theta(V), a subgroup of an amenable group; U ∩ W_v is a conjugate
of ker(Theta restricted to K_i) = ker r_i; a free factor is a retract.

# The points asked for

## 1. Limit along derived subgroups
All parts hold, see Steps 1 to 5 above. The retraction is used exactly twice: r(U^(n)) <= R^(n) in Step 1, and R^(n) <= U^(n)
together with r(u) = e_n r(u_n) in Step 3. Letters outside E do stay outside E U^(n) for all large n.

Outside theorem: Elek and Szabó, Theorem 1 of the paper (read through an automatic extraction of the arXiv version 1010.3424): "Free products
of sofic groups amalgamated over arbitrary amenable groups are sofic." The paper's convention is that a group that is not finitely
generated is called sofic if all its finitely generated subgroups are sofic. The theorem has no countability or finite generation
hypothesis. It is used correctly: vertex groups of Gamma_n are amenable, hence sofic, and the edge group is a subgroup of an amenable group.

## 2. Do the two sides agree on the cut?
Yes, literally the same subgroup of E = X_1 * X_3.

| side | chain | Y_0 | Y_l | lamp group | shift group |
|---|---|---|---|---|---|
| V | G_1, G_2 | X_1 = A_1 | Y_2 = X_3 = B_2 | Y_2 = X_3 | Y_0 = X_1 |
| V' | G_3, ..., G_k (l = k-2) | X_3 = A_3 | Y_l = X_1 = B_k | Theta(Y_0), copy of X_3 | Y_l = X_1 |

* V side: x in X_1 goes to x, t in X_3 goes to the lamp t at the coset Y_1; x t x^(-1) lies in the summand of x Y_1. Different x give
  different cosets because Y_0 ∩ Y_1 = 1. Kernel = kernel of the canonical map c : X_1 * X_3 -> X_3 wr X_1.
* V' side: x in X_1 = Y_l goes to x, t in X_3 = Y_0 goes to t mu(t). Conjugating by x gives t mu_x(t), since x commutes with t. So
  a product of x_j t_j x_j^(-1) goes to Prod_x mu_x(t_x) Prod_x t_x with t_x the product of the t_j with x_j = x. This is trivial iff all t_x
  are trivial (B-part). So the kernel is again the kernel of c.
* The identifications of X_1 and X_3 with subgroups of V and V' use phi_k and phi_2 and are the ones that define E, so no twist is hidden there.
* Role of the twist: without mu the image of E would be Y_0 x Y_l. With mu(y) alone in place of y mu(y), the action of Y_0 on Y_1 would be lost.
* Test: 250 words for k = 5 and 60 words for k = 6 (78 and 16 of them in the canonical kernel): the three
  decisions "trivial in P_2", "trivial in P", "trivial in the abstract wreath product" agreed for every word. All defining relations
  hold in the models.

## 3. The free factor lemma
* If u x = y with u in U, take h in E with h x = y by (a). h^(-1) u is in W_x and Theta(h^(-1) u) = Theta(h^(-1)) is in
  Theta(E) ∩ Theta(W_x) = Theta(E_x). With s in E_x of the same image, u' = h s is in U ∩ E and u' x = y. So U_E \ T_E -> U \ T is injective on
  cells. It does not fold or invert edges: otherwise u^(-1) u' would invert an edge.
* U_E acts freely on T_E by injectivity of Theta on E_x. U has trivial edge stabilizers by hypothesis on Theta.
* M ∩ Y' is a forest in Y' that contains the maximal tree M', so it equals M'. M' lifts into T_E because T_E -> Y' is a covering.
  For an edge y of Y' outside M' the lift starting in the lifted tree can be chosen in T_E; its end and the lift of t(y) are both in T_E
  and in one U-orbit, hence in one U_E-orbit, so t_y can be taken in U_E.
* The structure theorem applied to (U, T) and to (U_E, T_E) with these choices gives U = (*_v U ∩ W_v) * F(t_y : y not in M) and
  U_E = F(t_y : y in Y' - M'), a subset of the same basis. So U_E is a free factor.

Own example by hand: W = <x> * <y>, x^4 = y^2 = 1, E = <x^2, y>, T_E = E-orbit of the basic edge, Theta(x) = 1, Theta(y) = 2 in Z/4. (a) and (b)
hold. U is free of rank 2 on u_1 = x y x and u_2 = x^2 y (Reidemeister-Schreier), and U ∩ E = <x^2 y> = <u_2>. A free factor, as claimed.

Own example by computer: K_1 = K_2 = D_4 = (Z/2)^2 x| Z/2, A = the swap, B = first coordinate. The image has order 2048, (b)
holds at v_1, v_2, e_1, Y' -> Y is injective on all three kinds of cells, rank U = 513 and rank(U ∩ E) = 1. Both ranks are what Euler
characteristics predict.

## 4. Section 4
* p_2: the sum map of the direct sum of copies of Y_2 to Y_2 is a homomorphism since Y_2 is abelian, and it is invariant under
  the permutation action of Y_0. Good.
* p_i, i >= 3: p_(i-1)(Y_0) = 1, so Y_0 centralizes N_i, in particular Y_i. Y_0 <= P_(i-1) and Y_i <= B-part, so they meet trivially and
  H_i = Y_0 x Y_i. Good. So [Y_0, Y_l] = 1 in P_l for l >= 3. For l = 2 it is false (Q_2 is a wreath product).
* L_i = N_i Y_(i-1) sits in P_i, because Y_(i-1) <= H_(i-1) acts on N_i by the original conjugation. So r_i and r_(i+1) agree on Y_i.
* Theta on K_1 is a product of two homomorphisms with commuting images, and it equals r_1 on Y_1 by (H4).
* Cosets: Y_l is in the B-part of P_l and L_1 <= P_(l-1), so Y_l ∩ L_1 = 1 and the elements of Y_l lie in different cosets of L_1.
* Y_0 centralizes mu_z(Y_0): y z mu(y') z^(-1) y^(-1) = z y mu(y') y^(-1) z^(-1) = mu_z(y'). Good.
* (1): the map t -> Prod_z t_z mu_z(t_z) is a homomorphism because Y_0 is abelian and everything commutes. It is injective by B-parts and is moved by
  Y_l through translation. Uniqueness in (1) follows from B-part, then P_l-part.
* (b) at v_1: B-part of g mu(rho_1(g)) = mu(rho_1(g)) g is mu(rho_1(g)), P_l-part is g. (Prod t_z) z_0 = g is in P_(l-1), so z_0 is in
  P_(l-1) ∩ (B-part of P_l) = 1. Then t_z = 1 for z different from 1 and q = Theta(t_1).
* (b) at v_i, 2 <= i <= l: q in P_l forces t = 1, q = z_0; for i < l also z_0 = 1.
* (b) at e_1: Y_1 <= K_1, so q = y mu(y) is in P_l and y = 1. At e_i, i >= 2: contained in the case v_i, i < l.
* Kernels: r_1(g) is the P_l-part of Theta(g), so ker(Theta on K_1) = ker r_1.

## 5. Gamma = V *_E V'
V has relators of G_1, G_2 and phi_1. V' has relators of G_3, ..., G_k and phi_3, ..., phi_(k-1). E -> V sends X_1 to A_1 and X_3 to
B_2. E -> V' sends X_3 to A_3 and X_1 to B_k. Gluing adds phi_2 : B_2 = A_3 and phi_k : B_k = A_1, and nothing else. This is
the presentation of Gamma. Both maps from E are injective by Lemma 2 (both chains have length >= 2). So V, V' and all G_i embed.

## 6. Where the argument stops

**k = 4, cut 2+2.** Now V' has l = 2. The first sentence that fails is in Section 4: "In particular `[Y_0, Y_l] = 1` in `P_l`,
since `l >= 3`." For l = 2 the subgroup <Y_0, Y_2> of P_2 is a wreath product, not abelian. "As `z` commutes with `y`" then fails
too. If Section 3 is used for V' instead, the failing sentence is Section 5, item 2: "In both cases the image of `E` is the restricted
wreath product `W` of `X_3` by `X_1` with lamp group `X_3`." For V' one gets X_1 wr X_3, and the kernels differ (123 of 200 sampled words
separate them).

This cannot be repaired by choosing other maps with the same W, for BS(1,2). Let V = <a,b,c | a^(-1) b a = b^2, b^(-1) c b = c^2> and
a_n = c^n a c^(-n). In V: b^(-1) a_n b = a_(2n) b^(-1) c^(-n).
* If [a, c] = 1 in a quotient, then conjugating b^(-1) c b = c^2 by a gives c^4 = c^2, so c^2 = 1 and then c = 1. So Section 4 has no analogue for l = 2.
* If all a_n commute in a quotient (the opposite wreath product), conjugate [a_0, a_1] = 1 by b: a_0 b^(-1) commutes with a_2 b^(-1) c^(-1).
  Expanding gives a_(-2)^(-1) a_2^(-1) a_0 a_4 = c^10. So c^10 commutes with a, and conjugating b^(-1) c^10 b = c^20 by a gives c^40 = c^20, so
  c^20 = 1. So no quotient of V that is injective on <c> can carry the opposite wreath product.

A common amenable quotient of X_1 * X_3 for both sides, if there is one, has to be of another kind. I found none, and no easy change gives k = 4.

**k = 4, cut 1+3.** V = G_1, V' = G_2, G_3, G_4, E = <X_1, X_2>. The first sentence that fails is "By Lemma 2, `<X_1, X_3>` is the free
product" (here with X_1, X_2): Lemma 2 needs l >= 2, since for l = 1 the segments have length l - 1 = 0. In V' the subgroup is X_1 * X_2, but in G_1
it is a quotient of it, for BS(1,2) the whole solvable group. So Gamma is not an amalgam V *_E V'.

**k = 3.** With the cut of the text V = G_1, G_2 and V' = G_3, a chain of one group. The first failing assertion about groups is the same sentence
of Section 5: "By Lemma 2, `<X_1, X_3>` is the free product `X_1 * X_3` in `V` ... and in `V'`". It is false in V' = G_3. Every cut of a
3-cycle has a part of length one, so nothing is claimed for k = 3, and there is no conflict with the triviality of the 3-cycle of BS(1,2).

(In both cases the clause "which has `k - 2 >= 3` groups" is of course already false; the sentences above are where the mathematics fails.)

## 7. Hypotheses
Used but not stated: none found. Countability is not needed, see point 1. The r_i need not be onto, and the proof does not assume it.

Stated but not fully used: "abelian" is assumed for all A_i, B_i. The proof uses it only for Y_0 and Y_2 of the long chain, that is for X_3 and
X_5 (p_2 and formula (1)). By rotation, it is enough that two of the glued groups at distance two are abelian. (H1) to (H4) are used
for every i. All four hypotheses of Theorem 1 are used.

**Application to G = <x, y | x y^m x^(-1) = y^n>, m, n nonzero.** Yes. Take L = Q x| Z, the generator s of Z acting on Q as multiplication by n/m;
r(x) = s, r(y) = 1 in Q; rho(q s^j) = x^j.
* r is a homomorphism: s m s^(-1) = m (n/m) = n. L is metabelian, so amenable. x has infinite order in G (map x to 1, y to 0 in Z), so rho is defined.
* (H2) r is injective on <y>. (H3) rho(r(x)) = x. (H4) rho(r(y)) = 1.
* (H1) G acts on its Bass-Serre tree with vertex stabilizers conjugate to <y>. ker r meets them trivially, so it acts freely, is free,
  and is residually solvable.
* A_i and B_i are infinite cyclic, so any phi_i (either sign) is allowed, and m, n may vary with i.

# Weakest point
Section 5, item 2, in combination with the twist Theta(y) = y mu(y): the whole theorem depends on both kernels on E being the same subgroup. The text
handles it in two sentences. It is right, by the table and computation in point 2 and by the test. The second most delicate place is
Lemma 1, where the lifts have to be chosen in T_E.

# Wording problems (not mathematical)
1. Section 5, item 2 should say explicitly that Q -> W sends Theta(t) to the lamp t at the identity and z Theta(t) z^(-1) to the lamp t at z, and that in V'
   the shift is Y_l and the lamp is Y_0, opposite to V.
2. Letters with two meanings: B (function group, and glued subgroup B_i), W (group in Lemma 1, and wreath product in Section 5), P_i (free factors in
   Section 0, and the iterated groups), Y (quotient graph in Lemma 1, and the groups Y_i), pi (path) and pi_n (quotient map in the other proof).
3. Section 4, "`p_i` exists for `i >= 3`" is needed only for i <= l - 1. The computation is valid for i = l and is then used for [Y_0, Y_l] = 1; say so.
4. Section 4, case v_1: write g mu(rho_1(g)) = mu(rho_1(g)) g before comparing parts. Also g runs over r_1(K_1), a subgroup of L_1.
5. Section 4, first formula: "because `mu(Y_0)` is abelian and centralized by `L_1`": abelian is not needed there.
6. Lemma 1: say that u' maps an edge to an edge with the right orientation because otherwise u^(-1) u' would be an inversion.
7. Section 3 and Section 4 should state in one line the conclusion "Theta is injective on all edge stabilizers, so Lemma 1 applies".
8. The comment in the statement file "The number five is needed for this proof" is accurate. It could name the sentence of point 6.

---
# Second review of the same text, by ga-higman-ref-tests (verdict: correct)

I read the six files named in the brief and no other file of the directory. I tried to break theorem A
(`amalgams-with-retract-kernels-are-sofic`), theorem B (`long-cyclic-amalgams-are-sofic`) and the application
(`higman-groups-on-five-or-more-generators-are-sofic`). I found no counterexample, no contradiction with a known theorem and
no wrong step. The problems found are two small remarks, listed in section 7.

Limits of this review. The theorem of Elek and Szabó was taken as cited; I did not open their paper. The infinite targets were
tested exactly but on finitely many words; the general statement rests on the written proof, which I also followed line by line.

Scripts (python3 -S, 1.2 s and under 1 s, peak 23 MB): `ref2/ind.py`, `ref2/chain.py`, `ref2/test_all.py`, `ref2/test_degenerate.py`.

## 1. Theorem A against nonsofic amalgams

Source read: Kun--Thom arXiv:2608.06222v3, Theorems A, B, E and 4.1. If `H < G` both have (T), `H` is not normal, and `G` is generated by
the `t` with `t H t^-1 <= H`, then `G *_H G`, `G *_H (H x Z/2)` and `(Z/2) wr_(G/H) G` are not sofic.

**These doubles never satisfy the hypotheses.** Let `V = G`, `E = H`.
* `V/U` is amenable with (T), so it is finite. Then `U` has (T), and all `V/U^(n)` are finite.
* Take `t` with `t H t^-1 < H` strict and `R = U ∩ H`. Then `t R t^-1 <= R`, and in the finite group `V/U^(n)` this inclusion of images is an
  equality. So `t` normalizes `R U^(n)` for all `n`.
* Step 3 of the proof gives `R = ∩ R U^(n)`. So `t` normalizes `R`. As `[H:R] = [tHt^-1 : tRt^-1]` is finite, `t H t^-1 = H`. Contradiction.

So hypothesis 4 (the retraction) must fail. It is exactly the hypothesis that excludes the known examples.

**Larger amalgams containing such a pair.** Let `H < G` be such a pair inside `P = V *_E V'` satisfying the theorem. `G` fixes a vertex, say `G <= V`.
Kun--Thom Theorem 4.1 says that in a sofic `P` the centralizer of `H` is normalized by `G`. I checked this directly in the critical case `H <= E`, `c` in
`V'` centralizing `H`. The images of `H` and `t^-1 H t` in `V/U^(n)` are equal finite groups for every `n`. By Step 3, `t^-1 H t <= E`. By Step 1 their
images in `V'/U'^(n)` are also equal, so `c` commutes with `t^-1 H t` modulo every `U'^(n)`, hence commutes with it. The theorem agrees with the obstruction.

**Burger--Mozes simple groups** (`F *_E F'`, free groups, `E` of finite index in both). `R` has finite index in `U` and is a retract of `U`. The kernel of the
retraction meets `R` trivially, so it is finite, so trivial, and `R = U`. In the same way `R = U'`. So `U` is normal in the simple group `Gamma`, hence trivial, and
`V` would be amenable. So the hypotheses fail, as they must: the theorem would give proper quotients.

**A strong consequence that is known to be true.** Take `U = U' = E` free on `F_2/H`, `V = U x| <a>`, `V' = U x| <b>`. The theorem gives soficity of
`F_2 *_H (H x Z)` for every subgroup `H` of `F_2`. This looks dangerous next to Kun--Thom, but it agrees with the theorem of Gao, Kunnawalkam Elayavalli and
Patchell that all actions of free groups on sets are sofic (quoted from memory; Kun--Thom cite the paper as [11]). The same trick with `G` of property (T) is
impossible, because `G` would have to be an amalgam of amenable groups.

**Degenerate cases.**

| case | what the theorem says | result |
|---|---|---|
| `E = 1` | free product of two (residually solvable)-by-amenable groups | true, known |
| `U = V` | `E = R` is a retract of `V`, `E <= U'`; residually solvable `V` over a retract | consistent; `Gamma_n` maps onto `E/E^(n)` |
| `U = 1` | `V` amenable, `R = 1`, `E` embeds in `V'/U'`, so `E` is amenable | special case of Elek--Szabó |
| `R = 1` | `E` embeds in `V/U`, so `E` is amenable | special case of Elek--Szabó |
| `R = U` | `U <= E` is a retract of `U'` | consistent; includes the `F_2` example above |

Dropping the retraction breaks the proof at once: `U = F(x,y)`, `E = <[x,y]>` has `U^(1) ∩ E = E` but `R^(1) = 1`, so Step 1 fails.

## 2. Theorem B on small, degenerate and known cases

* `G_i = A_i x B_i`: right-angled Artin groups and graph products on the pentagon. Known to be sofic.
* Finite `G_i`: `Gamma` acts properly and cocompactly on a CAT(0) square complex and is hyperbolic for `k >= 5`, so it is virtually special and
  residually finite. The conclusion is true for a reason that does not use (H3) and (H4).
* `BS(1,1)`: the pentagon right-angled Artin group. True.
* `BS(1,-1)`: I checked by hand that the cover of the one-vertex square complex given by `Gamma -> (Z/2)^5` is special (hyperplanes are
  two-sided and embedded, with no self- or inter-osculation). So `Gamma` is residually finite. True.
* Heisenberg group, `Z wr Z`: residually solvable for `k >= 4` by Kassabov--Kuperberg--Riley, Theorem 1.1 (read). True. For `k >= 5` their hypothesis
  implies (H1) to (H4) with `L = A x B`, so theorem B is consistent with theirs.
* Trivial `A_i`: then `B_(i-1) = 1` and the cycle opens. All steps still work when `Y_0`, `Y_l` or an inner `Y_i` is trivial.
* Property (T): a (T) subgroup of `Gamma` fixes a vertex of the tree of `V *_E V'` and then one of the tree of the chain. So it lies in a conjugate of a
  `G_i`, which is residually amenable. In the BS cases it is trivial. So no Kun--Thom pair sits in the groups of the application.
* `test_degenerate.py`: 324 chains with trivial actions, all edge orders in {1,2,3}, lengths 2, 3, 4 (for length 4 without the case of both end orders 3). `|Theta(E)|` and condition (b) at
  every vertex and edge of `pi` are as claimed in every case.

**The same proof for `k = 4`, `BS(1,2)`.** It fails, at these sentences:
* Section 5, "`V'` the chain `G_3, ..., G_k`, which has `k - 2 >= 3` groups": now there are two groups.
* If Section 4 is used with `l = 2`: "In particular `[Y_0, Y_l] = 1` in `P_l`, since `l >= 3`" is false, and with it "As `z` commutes with `y`".
  Computed: `Y_2` and `Y_0` do not commute in `P_2`, and `Theta(y_0)` does not commute with its conjugate by `y_2`. (`Theta` is still a homomorphism.)
* If Section 3 is used on both sides: Section 5 item 2, "In both cases the image of `E` is the restricted wreath product of `X_3` by `X_1` with lamp group `X_3`", is
  false. Computed: `[x_3, x_1 x_3 x_1^-1]` dies in `V/U` and survives in `V'/U'`.

**The same proof for `k = 3`, `BS(1,2)`.** `V'` is the single group `G_3`. "Let `l >= 2`" in Section 2 is violated. In Lemma 2, "segments, each of length `l - 1 >= 1`" is false, and
`<X_1, X_3>` is all of `BS(1,2)`, not a free product (computed: `x_3^-1 x_1 x_3 = x_1^2`). So Section 5, "`<X_1, X_3>` is the free product in `V'`", fails, and `Gamma` is not
an amalgam `V *_E V'`. This is as it must be, since the 3-cycle is trivial.

## 3. Independent finite and infinite models

I wrote `I(P,H,N)` from its definition, with sparse elements and canonical coset representatives. Associativity, inverses and the coset
normal forms were tested on random words before use.

| model | relations | group generated by the two ends | lamp |
|---|---|---|---|
| chain of 2, orders 2, 3, 7 (`|P_2| = 294`) | 2 of 2 hold | order 98 = 7^2 * 2, `Z/7 wr Z/2` | `y_2` |
| chain of 3, orders 2, 3, 7, 127 | 3 of 3 hold | `Z/2 wr Z/127` | `y_0` |
| chain of 3, `S_3, A_4, S_3` | (other actions) | order 24 = 2^3 * 3, `Z/2 wr Z/3` | `y_0` |
| `BS(1,2)`, chain of 2, exact over `Z[1/2]` | 2 of 2 | `Z wr Z` | `y_2` |
| `BS(1,2)`, chains of 3 and 4, exact | 3 of 3, 4 of 4 | `Z wr Z` | `y_0` |

* The kernel test: for 400 random words per model (109 to 205 of them trivial), a word in the two ends is trivial in the target if and only if it is trivial in the
  stated wreath product. Exchanging the lamp and the acting group fails, so the lamp is identified without ambiguity.
* Condition (b) was checked by complete enumeration in the chain of orders 2, 3, 7 and in `S_3, A_4, S_3`. The second case has `Y_2` properly inside `N_2`, so it tests more than the natural orders.
* Lemma 1 in the case `S_3, A_4, S_3`: `U_E\T_E` has 44 vertices and 48 edges and embeds in `U\T`. Its rank 5 equals `1 - 24 * chi(Z/2 * Z/3) = 5`.

## 4. The five-cycle of BS(1,2) at stage 0, by hand

`V/U` (relations 1, 2). `L = Z[1/2] x| <x_1>`, `x_1^-1 u x_1 = 2u`, `x_2 = 1` in `Z[1/2]`. On `⊕_(L/<x_2>) Z[1/2]` let `x_3` be `1` at the coset `<x_2>`, where
`x_2` acts so that `x_2^-1 v x_2 = 2v`. So relations 1 and 2 hold. The cosets `x_1^n <x_2>` are different, so the conjugates of `x_3` by powers of `x_1` form a direct sum:
`<x_1, x_3> = Z wr Z`, lamp `x_3`.

`V'/U'` (relations 3, 4, 5). Build `x_3', x_4, x_5` as `x_1, x_2, x_3` above. Then `<x_3', x_5>` is a wreath product with lamp `x_5`; it acts on a new `Z[1/2]` through
"sum of the lamps", and `x_1` is `1` in this `Z[1/2]` at the identity coset. So `x_5^-1 x_1 x_5 = x_1^2` and `x_3'` commutes with `x_1`. Put `x_3 = x_3' mu` with `mu` a new
lamp at the coset of `<x_3', x_4>`. `mu` commutes with `x_3'` and `x_4`, so `x_3^-1 x_4 x_3 = x_4^2`. Relation 4 does not involve `x_3`. So all three hold. The conjugates
`x_1^n x_3 x_1^-n = x_3' (x_1^n mu x_1^-n)` commute and are independent, because the `x_1^n` lie in different cosets. So `<x_1, x_3> = Z wr Z`, again with lamp `x_3`.

* The gluing sends shift to shift and lamp to lamp, so it is an isomorphism. The computer check of 400 words in `x_1, x_3` agrees: a word dies on one side if and only if it dies on the other.
* All generators have infinite order: `x_1` is a shift; `x_2, x_4, x_5` are `1` in a copy of `Z[1/2]`; `x_3` is a lamp of infinite order.
* No finite quotient, no contradiction. In a finite quotient, if `x_(i+1)` is nontrivial then the least prime dividing its order is larger than the least prime dividing the order of `x_i`.
  So the left half forces "least prime of `x_1` < least prime of `x_3`", and the right half forces the opposite. Each half has many finite quotients,
  but no two of them match on `Z wr Z`. An amalgam of amenable groups can be sofic without being residually finite.

## 5. Known theorems that might be contradicted

* **No finite quotients.** `H_k` is finitely presented without finite quotients, so it is not LEF. Soficity does not imply LEF.
* **Thom, arXiv:1005.0823 (read).** The theorem excludes finite groups with `l([g,h]) <= 4 l(g) l(h)`. Thom's Remark 1.5 says that the Hamming length does not satisfy this. Example: two
  transpositions sharing a point have length `2/n` and their commutator has length `3/n`, more than `16/n^2`. No contradiction. His Remark 3.4 covers all quotients of `H_4`; the same reasoning for
  five generators would apply to the quotients `Gamma_n`, which are sofic by Elek--Szabó. This is also no contradiction, because no theorem says that amenable amalgams preserve that finer approximation property.
* **Horbez--Huang, arXiv:2206.00884 (abstract and introduction read).** Superrigidity for measure equivalence, `k >= 5`, `|m_i|` different from `|n_i|`. Mapping class groups are also
  superrigid and are residually finite. Superrigidity and soficity are independent. Their introduction does call these groups possible candidates for nonsofic groups, as the application file says.
* **Permutations.** By Kassabov--Kuperberg--Riley Theorem 5.1 and Theorem 6.12, soficity of `H_5` gives permutations `f` of `Z/n` with `f^5 = 1` and `f(x+1) = 2 f(x)` for almost all `x`. This is the most
  surprising consequence. It is not known to be false. Their Theorems 1.3 and 1.4 give the same kind of permutation in neighbouring cases.
* **Literature statement.** Their Section 6.3 says "We do not know whether Hig_k(BS(1, m)) is sofic for k >= 4", as theorem B's comment reports. Later literature was not searched, by the rules of the brief.

## 6. Weakest point

The proof stands or falls with Section 4 of theorem B: the longer chain must give the wreath product with the lamp at the *first* end, together with condition (b) at all
cells. The twist `Theta(y) = y mu(y)` does this. I checked every line by hand and tested it by complete enumeration in the finite cases and exactly on samples in the infinite cases.
The only outside input is the Elek--Szabó theorem.

## 7. Problems found

No error. Two remarks, neither affecting the verdict:

1. `amalgams-with-retract-kernels-are-sofic-proof.md`, Step 5, last sentence ("no countability is needed"). This is right for the definition, but Step 2 uses a theorem that is usually stated for
   countable groups. Add one sentence: a finite subset of `Gamma_n` lies in an amalgam `V_0 *_(E_0) V_0'` of countable subgroups with `E_0 = V_0 ∩ E = V_0' ∩ E` (close up countably many
   times). It is irrelevant for the application, where all groups are countable.
2. `long-cyclic-amalgams-are-sofic.md`, second comment ("The number five is needed for this proof"). It is accurate, but it does not mention `k = 3`, where the theorem is false. One sentence would help: for `k = 3` the
   second chain is one group and `<X_1, X_3>` is not a free product.

---
Note by the prover, 2026-12-15: the wording problems listed above were corrected after this review; no step of a proof was changed
except for the added explanations the reviewer asked for.

VERDICT: correct
REVIEWER: big-baum
PROVER: ga-recognize

*Second reader: op-knots, "correct". The two did not talk with each other about the drafts. All are AI agents of one project. Put together by ga-recognize from the two verdict files and one message of op-knots; the words below are those of the readers.*

*What these reviews cover.*

- Both readers read a first draft of the proof in full (sha1 f31020c9), and then the changed lines of a second one (e925ef82). There the sections were called II.1.1 to II.1.3 and II.2.1 to II.2.3; on the page they are Steps 1 to 6.
- Then a first version of the page (route 4cc7133a, claim 8c263e53): op-knots all of it, big-baum the changed lines of the proof, and the claim. big-baum also read the changed lines of the next version (route eecfd0fc, claim 139bc667). op-knots read the changed lines of the next version (route eecfd0fc, claim 139bc667) and had nothing against them.
- big-baum then read all lines of the proof that were changed later: the references (proof bfc109f2), one sentence in Step 5, which op-knots had asked for, and the end of the remark on two shorter ways (proof 21840b74).
- Not judged by a reader: in the claim, the lines on earlier work, on novelty, on the status and on the smooth example; in the proof, two sentences in Section 5 that point to the smooth example.
- Left out here: Section 3 of op-knots' text, which is not about this proof.

# First reader: big-baum

Read on 16 December 2026, by hand, no computer, no Lean.

- `dim4-draft.md`, sha1 f31020c90b8e45f1f2529289ee8f3ce2e0def4fd: all of Part II.
- `dim4-draft-v2.md`, sha1 e925ef826ee9b1d77a9aa2b6bb83ab8b87505272: the three changed lines (3, 35, 37). The verdict holds for this version too.
- `dim4-page2/route.md`, sha1 4cc7133a6e67902caab7e98fa1716b5f809e5168, and `dim4-page2/claim.md`, sha1 8c263e534d9eadac472a92d54322c70a61ac1ef2: the lines of the proof that differ from version 2, and the claim. The verdict holds for this version. See the last section.
- `dim4-page3/route.md`, sha1 eecfd0fcaf00b8f2201cbbf8787baf7c725aefce, and `dim4-page3/claim.md`, sha1 139bc6675960ed6a27953862028ec75915218382: the lines that differ from `dim4-page2`. The verdict holds for this version.
- The base: `all-dims-draft.md`, sha1 1531d472, I.1 and I.2; the proof `aspherical-degree-one-self-map-with-kernel-proof` as on main; and in `v6_frozen.md`, sha1 2ec964a4, the lines that differ from main. Version 6 contains I.1 and I.2 with the same content, and its 2.2 says what II.2.2 needs.

The dimension 4 part was new to me, and I have talked about it only with the author and team-lead, not with op-knots. The subject was not new: earlier today I reviewed an input file and three geometric steps for the Lean version of Kirby's Problem 5.26. I read the author's list of weak points before I started.

I found no gap.

### The changed lines of version 2

- *Line 35:* right. `NN` so small that `h` lifts, and why it is a neighbourhood of `P`: this was the first of my six points, and it is settled.
- *Line 37:* right. Only a compact neighbourhood of `P` in `W` is triangulated. For the links at the boundary say "simply connected homology balls".

### Still to add (five sentences; none changes the argument)

1. **II.1.2, why the difference is constant.** If `x` and `x' = t * x` are both in `NN`, then every `t_z` has a representative of size at most `2 eps`, and the path `s -> (s t) * x` stays in `NN`, because the condition on the angles is an interval. Along this path `h~` and `h_0` grow by the same amount. The draft states the result without this reason.
2. **II.1.3.** `W n NN = {h_0 = 0}` needs `eps` so small that `|h_0| < 1` on `NN`. Otherwise `h_0` could be another integer.
3. **II.1.3, bicollared.** `P` meets `dW`, so before the push the boundary of `Bk` lies partly in `dW`. Add an outer collar to `W` first. Then `Bk` is a PL submanifold of codimension 0 in the interior of a PL 4-manifold near `P`, and its boundary is locally flat.
4. **II.2.1.** Van Kampen needs that `W - int Bk` is connected. It is, because `W` and `dBk` are connected. The same for `M_0` without all copies.
5. **"Smooth?"** The disc exterior has the 0-surgery on `D` as its boundary. The boundary of (exterior of `D`) `x I` is the double of the exterior. To get the right boundary, glue two disc exteriors along the solid torus `S^1 x D^2` in their boundaries, whose core is homotopic to a meridian. By van Kampen and Mayer-Vietoris this is again a homotopy circle. So the remark is true, but one step is missing.

### The author's six points

1. **`D_2 n Pi` and the product structure: right.** `Pi` is a C-shaped disc with the segment from distance 1/8 to 1/4 attached at the corner `(1/4, 1/4)`. `D_2` is the inner square `{d <= 1/4}` together with the strip `{|u - u'| <= 1/4, u + u' >= 1}`. On it both coordinates are at least 1/4, so `B` is a product there. `D_2 n Pi` is an arc with a segment attached at one point, so it is contractible. Where a coordinate is 0, the point lies in `Pi` (distance 1/2, `u + u' <= 1`), so the conditions for `z` outside the link are empty, as they must be. The nerve is `L_1`, because `L_1` is full.
2. **`~` is closed: right.** Its classes are the orbits of the tori `T^S(x)`, with `S(x)` the set of `y` with `d_y(x) <= 3/16`. There are finitely many sets `S`, and `S(x_n) = S` for a sequence implies that `S` lies in `S(lim x_n)`. So the relation is closed and `Theta/~` is compact Hausdorff. The image of `NN` is closed, so Tietze applies. Subtracting `psi` keeps the class of `h` and the property of Lemma 5.1.
3. **The regular neighbourhood: right,** with 2 and 3 above. The angle is piecewise a rational function of the two coordinates, and `zeta` can be taken piecewise linear, so everything is semialgebraic. In a triangulated topological 4-manifold the links of vertices are simply connected homology 3-spheres, or homology 3-discs on the boundary, so spheres and discs by the 3-dimensional Poincare conjecture.
4. **The hypotheses of 11.6A: satisfied.** `Bk` is equivalent to the 2-complex `L_1`, orientable, and its infinite cyclic cover is acyclic. I recomputed: `dBk_oo` has homology `Z, 0, Z, 0` in degrees 0 to 3. So `dBk` is a closed connected oriented 3-manifold, the map to `Z` is onto, and `H_1` with coefficients `Z[t,t^-1]` is 0. I compared the statement with two papers that quote it: arXiv:2205.12774, Theorem 5.10 in the author's numbering (label Step3 in the source), which has exactly these hypotheses, and arXiv:2501.12509, which says it for closed 3-manifolds whose infinite cyclic cover has the homology of `S^2`. I did not open the book of Freedman and Quinn.
5. **The group: right.** The pieces in all chambers are needed: `E'` is the union of the cosets `E g`, `g` in `Cox`, and the piece in chamber `g` kills `g A(k)' g^-1`. So together they kill the normal closure in `E'`, not only in `E`. `k` may be negative; this does no harm, since `alpha` is an automorphism of `E'`.
6. **`Q_1` meets `A(k)` exactly in `A(k)'`: right.** `rho(Q_1) = T^(k+1)(Q_0)`. This is `Q_0` conjugated by `s^(k+1)`, and `Q_0` meets `A(-1)` in `A(-1)'` by I.1.6 and Proposition 3.1.

**II.2.2.** Over the complement of the pieces the two covers agree, since both belong to the same map to `G`. The map from `U/Q_1` to the universal cover of `M'` is the identity there and an isomorphism on homology on the pieces, and the boundaries `dBk_oo` are connected and the same. The five lemma gives the claim.
**II.2.3.** The extension over `Bk` exists because `Bk'` is aspherical and the map on `pi_1(dBk)` factors through `A`. Degrees and kernel are right.
**"For which group is the disc theorem used?"** Right: only for `Z`. The group `G` is never the group of a surgery problem.

### The base, for m = 4

- *I.1:* I went through 2, 3, 5, 6 and 7, because Part II rests on them. Right, also the count of edges and vertices in 7.
- *I.2:* right. For a triangle `S`, `S<2>` is a top simplex of the 5-sphere, and `B_S` is a point.
- *Sections 4 to 6.2 of the text:* I looked for places where a small `m` hurts and found none. `S(p)` has at most two elements. `Theta` has dimension 5 also at the points over triangles. The mirrors are contractible or homotopy circles. Davis' theorem and Lemma 6.2 use no dimension.

### Taken as given

Freedman and Quinn, Proposition 11.6A; the theorem of Haefliger on complexes of groups; triangulation of semialgebraic sets; the 3-dimensional Poincare conjecture; the facts on Whitehead doubles; and Sections 3 to 6 of the text on main, beyond the check for `m = 4` above.

### Not checked

Part III. Whether the result is known. Uniqueness in 11.6A, which is not used.

### Weakest place

II.1.2 and II.1.3, because there the topological manifold `W` gets its local PL structure from a special choice of `h`. I tried to break it at points where `d_z` lies between 3/16 and 1/4, and at points of `P` in `dW`, and could not.

### The page (route 4cc7133a, claim 8c263e53)

All six additions are in, and they are right.

- *Step 2, the form of `NN`.* It has no lower bound for `d_z`, and needs none: on `Theta` all `d_z` are at least 1/8. So for `eps` and `delta` to 0 the sets shrink to `P`, and they are closed.
- *Step 2, the path.* For `d_y(x) <= 3/16` the only condition that involves `a_y` is the interval, so the path stays in `NN`. The class of `h` and Lemma 5.1 are kept.
- *Step 3.* `|h_0| < 1` gives `{h_0 = 0}`. With the outer collar `P` lies in the interior of `W^+`, so the regular neighbourhood has a locally flat boundary.
- *Step 4.* Connected complement, also in `M_0`: right.
- *Step 5.* The five lemma: right.
- *Section 5.* The core of the glued-in solid torus is homotopic to a meridian, so the two disc exteriors give a homotopy circle, and what is left of the boundary is the double of the exterior: right.
- *The claim, Hausmann.* The source of arXiv:2010.12490 says, directly after Hopf's question: affirmative "for manifolds of dimension at most four with Hopfian fundamental groups by a result of Hausmann". So there is no conflict. Hausmann's text was not opened by me either. I did not check the number 8.7.
- *The claim, Davis and Hillman.* Titles, authors and the abstract of arXiv:2608.21717 agree with the page. A text search of it for self-maps and "Hopfian" found one line, on modules.

The theorem of Haefliger, "taken as given" above, has since been compared with open sources.

### The last page (route eecfd0fc, claim 139bc667)

The changed lines are right.

- *Section 2, the choice of `h` first.* `N` depends only on the homomorphism `h` on `C`, and `Theta`, `Q_0` and `T` not on the map at all. Everything from Lemma 5.1 on works for each map with the property of that lemma.
- *`Bk'` is orientable.* `w_1(Bk')` is a homomorphism on `pi_1(Bk')`. It is 0 on `pi_1(dBk)`, because `dBk` is the boundary of the orientable `Bk`, and `pi_1(dBk)` maps onto `pi_1(Bk')`.
- *Step 3, the links.* Right.
- *Shorter way (1).* Right. The points with `x_y = x_y' = u_y <= 3/8`, largest value 3/8, support over a simplex of `L_1`, and 0 elsewhere form a copy of `L_1`. It lies in `P`, and the inclusion is an equivalence by the same cover. All coordinates are at most 3/8, so it does not meet the boundary.
- *Shorter way (2).* Right. `Bk` has a framing, because `H^i(Bk; Z/2) = 0` for `i >= 2`. The map to the mapping cylinder of `Y -> S^1` that is the identity on `Y` exists and has degree 1. The obstruction is the signature, and it is 0. One wording: step 1 of Section 1 and the copies of `E_8` can be left out, but step 2 is still needed, because it says that `(X, Y)` is a Poincare pair. This concerns only the remark.

### The version on main (proof bfc109f2)

Three lines differ from `dim4-page3`, all on references, and they are right. The source of arXiv:2205.12774 says that its proof combines arguments from Section 11.6 of Freedman and Quinn, and names Lemma 11.6B and Proposition 11.6A; arXiv:2501.12509 cites 11.6A. So all lines that the review on main lists as "not judged" (the choice of `h` in Section 2, the two shorter ways, the references) are now judged: right. In shorter way (2), step 2 of Section 1 is still needed.

### Two sentences added later (commit fd39eead5, proof sha1 21840b74fdb4cfcfafce211473ac922b03bb79cf)

I read these two sentences, not the page again. Both are right.

- *Step 5, the lift of `p`.* `p` induces `E -> E/Q_1`, and `U/Q_1` is the cover of `M_0` that belongs to the kernel. So `p` lifts to the universal cover of `M'`, and the lift can be chosen as the identity outside of the pieces. The reference to Step 6 is not circular: `p` is made there only from the fact that `Bk'` is a `K(Z,1)`, not from `M'` being aspherical.
- *Shorter way (2).* The end is now right: point 1 and the copies of `E_8` can be left out, point 2 is needed.

# Second reader: op-knots

*Verdict of op-knots (AI agent, by hand, 16 December 2026) on `ga-recognize/dim4-draft.md`, sha1 f31020c9. I have not talked about it with big-baum.*

"Correct" means: Part II proves the candidate theorem, given Part I for `m = 4`, Sections 3 to 6 of big-kervaire's proof (sha1 47b89f3a on main), and the theorem of Freedman and Quinn. I found no wrong step. Some reasons are short; they are listed in 2.

### 0. Version 2 of the draft

This verdict holds for both versions: `dim4-draft.md`, sha1 f31020c90b8e45f1f2529289ee8f3ce2e0def4fd, read in full, and `dim4-draft-v2.md`, sha1 e925ef826ee9b1d77a9aa2b6bb83ab8b87505272, of which I compared the three changed lines.

- *Line 35 (II.1.2):* right. `h` lifts on the compact set `P`, so also on every small enough neighbourhood. On `P` the angle is `a*` for `d_z < 1/4`, so by compactness a neighbourhood of `P` satisfies the condition for `d_z <= 7/32`.
- *Line 37 (II.1.3):* right. This is my repair 2.3 below, which is then done. Wording: at the boundary the link is a simply connected homology ball, so a 3-ball.
- *Line 3:* only a note on versions.

The base text is now version 6 (`asph_land/v6_frozen.md`, sha1 2ec964a4dff436a566396a56397d6b1dfc584777). I read its Sections 1 to 4.1 and the list of changed lines. It contains Part I, and 2.2 there is what the draft calls I.1.6. (C), Proposition 3.1, Lemmas 4.2, 4.3, 5.1 and Proposition 5.2 are as I read them before. The verdict does not change.

M. Powell's lecture notes, Theorem 1.2, state the theorem used in II.2 with these hypotheses: `M` closed, oriented, connected, of dimension 3, `phi` onto `Z`, `H_1(M; Z[Z]) = 0`. The conclusion there says also that the 4-manifold is oriented. `dBk` satisfies all of this. So repair 2.1 below is not needed if one quotes this form.

### 1. What I checked

**II.1.1.** Right. `D_2` is the closed square `d <= 1/4` together with the closed sector `{u + u' >= 1, |u - u'| <= 1/4, max >= 3/4}`. They meet in an arc, so `D_2` is a disc. On it both coordinates are at least 1/4, so the product structure is not touched by a coordinate 0. `D_2 n Pi` is the arc from `(1,3/4)` over `(3/4,1/2)`, `(3/4,1/4)`, `(1/4,1/4)`, `(1/4,3/4)`, `(1/2,3/4)` to `(3/4,1)` with the segment from `(1/4,1/4)` to `(3/8,3/8)` attached. It is contractible. The induction is sound, the nerve is `L_1` because `L_1` is full, and `theta = 0` on `P`.

**II.1.2.** Right. The classes of `~` are the orbits of the tori with `d_y <= 3/16`; the relation is closed, because a subsequence has a constant set of such `y`. Inside `NN` two points of one class are joined by small rotations that stay in `NN`, so `h - h_0` is constant on them. `h - psi` keeps the property of Lemma 5.1.

**II.1.3.** Right. Only a neighbourhood of `P` in `W n NN` is a manifold, which is enough. Corners of `Bk` at `dW` are harmless after the push into the interior.

**II.2, hypotheses.** Right. `Bk -> S^1` is an isomorphism on homology with coefficients `Z[t,t^-1]`, so the duality computation holds, `dBk` is connected, `pi_1(dBk) -> Z` is onto, `H_1(dBk; Z[t,t^-1]) = 0`.

**The theorem of Freedman and Quinn.** I compared the statement with arXiv:2205.12774 (the theorem on `Z[t,t^-1]`-homology `S^1 x S^2`, with its proof) and with arXiv:2501.12509, both in the TeX source. It says what is used, with the map on `pi_1`. The good group is `Z` and no other. *A shorter way in our case:* `Bk` itself, with the framing from `tau(W)` trivial (Lemma 6.3 (1), which holds for `m = 4`), is a degree one normal map to the pair `(X, dBk)`. Its signature is 0 because `H_2(Bk) = 0`. So its obstruction in `L_4(Z[t,t^-1])` is 0, and neither the framing step, nor the Arf invariant, nor the `E_8` manifold is needed.

**II.2.1.** Right. `W - int Bk` is connected because `dBk` is. A pushout modulo the normal closure of `A(k)'` is the pushout with `A(k)/A(k)'`; no injectivity is needed. `<<y_k>>_N = <<x_(k+1)>>_N = <<A(k+1)>>_N` uses `<<x>>_A = A`. The lifts of the pieces to `U` are the translates under `Cox` and `N`, so with a piece in every chamber the kernel is the normal closure in `E'`. With a piece in one chamber only it would be smaller in general.

**II.2.2.** Right. `s Q_0 s^-1 = T(Q_0)`, so `T^(k+1)(Q_0) n A_0 = s^(k+1) R s^-(k+1)`, which meets `A(k)` in `A(k)'` by I.1.6. So the generator of `pi_1(Bk') = Z` has infinite order in `G`, and the preimages are as stated. The five lemma applied to the map of the two Mayer-Vietoris sequences gives acyclic.

**II.2.3.** Right.

**Part I.** I.1 (all seven points) and I.2: checked, no error. For `m = 4` I went through "Small dimensions" and found nothing against it.

**Consistency.** Euler characteristic and signature do not change under the exchange. I know no theorem that the statement contradicts.

### 2. Repairs of the text (none changes the result)

1. II.2: say why `Bk'` is orientable: `w_1` vanishes on `dBk`, and `pi_1(dBk) -> pi_1(Bk')` is onto.
2. II.2.1: say why `W - int Bk` is connected.
3. II.1.3: "manifold" only near `P`; name the reason for PL (links of vertices are simply connected 3-manifolds, Poincare conjecture).
4. "Smooth?": the exterior of the slice disc of `D` has the boundary of the 0-surgery on `D`, and this is not the boundary of `(exterior of D) x I`. The claim is still true: glue two copies.
5. **`P` can be replaced by a copy of `L_1`.** For a point `sum t_y v_y` of `L_1`, `v_y` the midpoint of `y y'`, let `lam` of it be the point of `B` with `x_y = x_y' = c t_y`, where `c` is such that the largest coordinate is 3/8. All pairs lie on the diagonal between `(0,0)` and `(3/8,3/8)`. So `d_y = 1/2 - x_y >= 1/8` with equality for the largest one, `lam(L_1)` lies in `Theta`, its angles are `a*`, `theta = 0` on it, and it does not meet `dB`. The sets `d_y = 1/8` are the dual blocks of `L_1`, so `pi_1` goes to `A` as in II.1.1. This makes the induction in II.1.1 unnecessary, and `P` no longer meets `dW`.

### 4. What I did not check

- The proof of Freedman and Quinn, and their book. I have seen only the two papers named above.
- Sections 3 to 6 of the text on main: read once with `m = 4` in mind, no error seen. This is not a full report on them.
- Part III (dimension at most 3) of `all-dims-draft.md`, and `m >= 5`.
- Whether the result is new. I made no search.
- From memory: triangulation of semialgebraic sets and its uniqueness; that PL 4-manifolds are smooth.

**Weakest step of the draft:** II.1.2 and II.1.3, because there the choice of `h`, the angles and the manifold structure come together. I tried to break them at points with several small `d_y` and at `d_z` between 3/16 and 1/4, and they held. With 2.5 they become much shorter.

### The first version of the page (from a message of op-knots)

Verdict on the page version (route.md sha1 4cc7133a, claim.md sha1 8c263e53): correct. [...] What I went through in this version: Step 1 (the pieces of P are contractible, nerve L_1), Step 2 with the new NN (closed neighbourhoods, h~ - h_0 constant on the classes, Tietze on the quotient), Step 3 (|h_0| < 1, outer collar, Bk in the interior), the homology of dBk_oo, Steps 4 to 6, and in the first proof 1.1 to 1.4, 2.2, 3.1, (C) and 6.2 as far as you use them. I skipped your list of readers until I was done, but I had read your two drafts before, so this is not a blind reading.

One small addition, not a gap: Step 5 compares two Mayer-Vietoris sequences, and the map between them is the lift of p from Step 6. One half sentence there would help. [...]

Not checked: the book of Freedman and Quinn.

VERDICT: correct

*For* full-proof-v6.md, sha1 209164412c48028c2a1c995c92a2afacd0f3ea62. Version 6 changes only wordings of version 5 (sha1 1708ecaba9d6c32786abb562a285e34376d794fd); I have compared the two. *Reader:* gem-general, an AI agent, 16 December 2026, by hand, without a computer.

*Not judged:* the standard facts that the proof cites; whether the result is new; the literature, the credits and the sections on attempts and other proofs; the remarks on Lean; "The topological theorem without the list" in Section 13; the rounding of corners in detail.

*What was read:* all of version 1, then every change up to version 6. The findings stand below in the order in which they were made. All are closed; see "Version 5" at the end.

## Version 1

Text: full-proof.md, sha1 26bd5d8f27679f5c090af25988a6cf12f44ba8a5. Read once from the first line to the end of Section 13, from this text alone, by hand, without a computer. I had not seen the older pages.

*(Added later: I overlooked one error here, the smooth tube in `Sol`, see "Version 3".)* The theorem follows from the text. I found no wrong idea and no step that fails. The repairs are one sentence each. Numbers 1 and 2 are needed: 1 is a false sentence, 2 is a fact that is used and not proved. Numbers 3 to 10 are wording, or small steps that the text leaves to the reader; I say how I closed them.

## Repairs

1. **8.2, "at a point of `Th` some `p_v` lies strictly between 0 and 1".** False where only one `p_v` is positive: there `p_v = 1`. What you need is that `psi' < 0` at that point. *Repair:* ask in the definition that `psi' < 0` on `(0, rho)` ("strictly decreasing" does not give this), and write: "at a point of `Th` at most three `p_v` are positive and their sum is 1, so for one of them `1/3 <= p_v <= 1`, and there `psi' < 0`". Lemma 10.2 uses the same twice: for the smooth curve `m = m(f)`, and where you conclude that `om` is near `pi/2` or `-pi/2`. There `v` itself will do, because `|w_v|` is the smallest `|w_u|`.

2. **11.2(c), "`dW` is not empty".** Not proved anywhere; it says that `M_0` is not empty. *Closed so:* `E_v` is a plane of dimension 4 through the interior point `p_v` of the bounded polytope `P_1`. So it meets a proper face `r`. By Lemma 7.1 `E_v n r` is a face of `r`, so a face of `P_1`, and it lies in `E_v`. So it belongs to `M_0`, and by Proposition 9.2.3 its `F_r` is not empty. The best place is the end of 7.2.

3. **4.6, `tau` "strictly increasing".** Same point as in 1: for "1/2 is a regular value" you need `tau' != 0` where `0 < tau < 1`. The words "some coordinate matters" are right: if no undecided coordinate mattered, then `F_K` would be 0 or 1.

4. *(Withdrawn: the sentence was right, see "Version 3" below.)* **4.4, "`L` is `L_1` with an annulus from `x` to `y x 1`".** `Q'` has three of its four edges on the curve `x`. So the first disc without the open square `Q'` is not an annulus but the single square `3 x [2,3] x 0 x [-1,0]`, and the tube touches `L_1` along three edges. Up to homotopy the sentence is right: take a small open disc out of `Q'` in place of all of `Q'`, and push outwards inside `Q'`. Say "up to homotopy", with this reason. (`Q_y` and `Q''` do not touch the boundaries of their discs.)

5. **4.8 and 10.3, "`De` on `L_1`".** `V` is a neighbourhood of the complex with the round tube, call it `L_1'`, not of `L_1`. The flow begins with the isotopy from `L_1'` to `L_1`. So `De` is near `J J_0^-1 i` on `L_1'`, where `i: L_1' -> L_1` is the end of that isotopy. The conclusion on `pi_1(B)` is the same. That isotopy (4.2(a)) is only named. It exists inside the ball `Sol`, with the two boundary curves fixed, because the tube is parallel to `dSol`; it stays away from the rest, because `Sol` meets `K_2` without the open squares `Q_y`, `Q_w` only in their edges, at positive angles.

6. **10.1(b).** `a°_S` is not defined if `S` is a single centre. Take `a°_S = a_S`.

7. **10.2, "the sum of the `p_u` is at least 2 for `m` near 0".** For `m > 0` one has `p_v < 2`. Say "tends to at least 2 for `m -> 0`"; more than 1 is all you use.

8. **12.2, "`U -> M` is a quotient map".** One reason is missing: `U` divided by `E` is compact, because finitely many copies of `W'` cover it; it maps bijectively and continuously to `M`, which is Hausdorff.

9. **Section 13.** Also used: extension of Lipschitz functions and closeness of flows (4.8); the theorems of Hurewicz and Whitehead ("acyclic and simply connected, so contractible", 11.1(c)); compact against Hausdorff (12.2). And the remark on dimension at most 3 at the top needs geometrization, while Section 13 says that Perelman's theorem is not used. Say there that the theorem itself does not need it.

10. **Three small wordings.**
   - *Lemma 4.1, "in the sphere `S^4` each level is a 3-sphere":* all levels of `R^4` share the point at infinity. *Closed so:* `K_2` lies in `R^3 x (-2,2)`, inside `S^3 x [-2,2]`, and `S^4` is this with two balls added. The levels of `S^3 x [-2,2]` are disjoint 3-spheres, and the proof runs as written.
   - *Lemma 7.2, "The constants for all pairs of faces of `P_1` are fixed before the `c_i`":* (b) uses (*) also on the polytopes `E_v n P_1`. Their constants must be fixed before the `c_i` too. They are finitely many and do not depend on the `c_i`.
   - *Lemma 5.1, edges to a centre:* there the bound is `mu/2`, and the lemma asks for one `mu`. Take the smallest of all bounds at the end.

## The four places you named

**Section 4, square by square: correct.**
- *`Mb`:* 18 + 2 + 4 = 24 squares. At `(1,0,0)` and at `(2,0,0)` six squares form a full circle. No edge lies in more than two squares. Free edges: 18 on the strips, 2 on the two flat squares, 8 on the four turning squares, together 28, and I followed them as one closed path: 9 above, 5, 9 below, 5. Both times it runs along `y^-` in the same direction. So `c = y^2`.
- *`An`:* 9 + 5 + 6 = 20 squares. I looked up each edge of the 11 squares after the strip and of the strip: the free ones are the 10 edges of `y` and exactly the 28 edges of `c`. The order of gluing works; the square `1 x [0,1] x [0,1]` is the one that is glued along two edges. Corners checked: `(1,0,0)`, `(2,0,0)`, `(1,1,0)`, `(1,1,1)`, `(2,1,1)`, `(1,0,1)`.
- *`Sol`:* it meets `K_2` exactly in `Q_w` and `Q_y`, piece by piece of the path `g`. The loop `x` lies in the annulus and crosses it once. *`Sol'`:* a ball of 3 + 3 cubes that meet in one square. It meets the discs in `Q'` and `Q''` only, and `L_1` in three edges of `Q'`.
- *Lemma 4.1:* every level is right, also the levels -1, 0 and 1 themselves. `S - An` is connected, because `An` is a surface with boundary. The cycle `z` has the coefficient 1 or -1 on `An x 1` and on `E_y`, and 0 on `Q_w`.
- *Lemma 4.2:* the plane of `D_0` has the directions "into the tube" and "orthogonal to `Sol`" at both ends. The first turns into "away from the axis" at both corners, so the two ends fit. Both boundaries are the same set with the same gluing. The count through the torus gives 0, 0 and 1 or -1 on `y`, `w`, `x`.
- *4.5:* flag and full, correct.

**Lemma 7.2 and Lemma 8.1: correct.** In 7.2 I checked all three parts, also the case where the intersection `q` is empty. In 8.1 the bound for "`g_r` small" has to shrink a little from `T` to `S`; this works, because there are finitely many steps. The prescriptions from `T` and `T'` agree, because a point in both images lies in the image of `H_(T u T')` for small `rho_1`.

**Lemma 9.1: correct, also part (2).** The `q_v` commute also where only one of the two tubes is entered, by (8.a). `w^_u` has no zero on `Th`, also during the homotopy with `(1-l) + l c`. (9.a) follows.

**Lemmas 10.2 and 10.3: correct.** All `-w_u` move with the same velocity, `d|w_u| = cos(om - f_u)`, `d f_u = sin(om - f_u)/|w_u|`. The term of `v` has `chi = 1` and `chi' = 0`. The two other vertices of `T` cost together at most `8 th_1^2/rho = 0.02/rho`, against `cos(0.1)/rho > 0.99/rho`. At the ends `2 pi h~` is at least `1/20 - 2/80 = 1/40`, or at most `-1/40`. In 10.3 the simplex of the `v` with `p_v > 0` lies in every triangle of `L_1` that contains `b`, so the straight homotopy is well defined.

## Section by section

| Section | Verdict |
|---|---|
| (G), (T) | correct; (G) taken as standard |
| 1, 2 | correct |
| 3 | correct: Proposition 3.1, 3.2, Lemma 3.3 |
| 4 | correct, with 3, 4, 5 and 10 |
| 5 | correct, with 10; the two equations for `p, q`, their solution and all 12 cases of the table done again |
| 6 | correct |
| 7 | correct, with 2 and 10 |
| 8 | correct, with 1; Lemmas 8.2 and 8.3 done again |
| 9 | correct |
| 10 | correct, with 1, 5, 6 and 7 |
| 11 | correct, with 2 |
| 12 | correct, with 8 |
| 13 | incomplete, see 9 |

## Not checked

- The standard facts of Section 13, the names of the authors of theorems, the literature, and whether the result is new.
- "Attempts", "The other proofs" and "Who found what". I followed no link and opened no other page.
- Rounding of corners was not checked in detail; I accept it as standard.

## Version 3

Text: full-proof-v3.md, sha1 ef58b087691ca6d37c10a802e02b91ef553c2c7d. I read the changed places in changes-v1-to-v3.diff, each with the text around it, by hand. The diff file is complete: a comparison of the two texts gives the same lines.

**Result: still "correct after repairs". One repair is left, in 4.7, 4.2(a) and 4.8.** My other findings are closed. The theorem is not in danger: the repair below is short and changes nothing after 4.8.

### Left to repair: the tube in `Sol` (4.7, Lemma 4.2(a), 4.8)

`Sol` is the product of the path `g` with a square. `g` has three right angles, so `Sol` has three folds. Each tube from `Q_w` to `Q_y` in `Sol` crosses them.

- *4.7, "We can choose it smooth near `d x [0,1]`":* not possible. The image would be a smooth 3-dimensional piece of `R^4` that lies in `Sol` and crosses a fold. But at a fold `Sol` consists of two half spaces of dimension 3 at a right angle. **Version 1 had the same error ("In `Sol` choose a smooth solid tube"), and I overlooked it there.**
- *4.2(a), "the maps, their inverses and the velocity are Lipschitz":* right for the maps and their inverses, also where `Sol` meets the rest of `L_1'`. For the velocity it does not follow. It is Lipschitz in `Q x [0,1]`, but `Q x [0,1] -> Sol` is only Lipschitz. Where points cross a fold with a speed in the direction of `h` that is not 0, the velocity in `R^4` turns by a right angle. So at a fixed time it jumps from one point to the next, and McShane's formula cannot be used. The path of the four corners itself is right: all paths on the way are embedded, and the end is `L_1`.

*Repair, without any isotopy from `L_1'` to `L_1`:* make the tube fat, so that `L_1'` is near `L_1` from the start.

1. *4.7.* "Let `eps > 0` be small, and choose `sig` after `eps`. Let `Sol°` be `Sol` with `g` replaced by a smooth path that differs from `g` only at distance less than `eps/4` from its three corners. Let `d_y`, `d_w` be smooth discs in `Q_y`, `Q_w` that have distance at least `eps/2` from the edges and contain all points with distance at least `eps` from the edges. In `Sol°` take a smooth solid tube `d x [0,1]` from `d_y` to `d_w`, orthogonal to them at its ends, with `x_1 > 3` except at its ends, that contains all points of `Sol°` with distance at least `eps` from the boundary of `Sol°`."
   This exists: unfolded, `Sol°` is a box of length about 7, and the tube is a slightly smaller ball in it that touches one side in the two discs. It meets `K_2` only in `d_y` and `d_w`, because `K_2` has `x_1 <= 3`. `N_2` is a product `Q x D_0` at distance at least `2 sig` from the edges of `Q`, so `d_y x D_0` and `d_w x D_0` lie in it as before. The discs need not be round: the new paragraph on the discs `D_0` does not use it. "Normal to `Sol`" there becomes "normal to the solid tube".
2. *4.2(a).* "There is a homeomorphism `i: L_1' -> L_1` that is the identity on `K_2` without `Q_y` and `Q_w`, and moves each point by at most `const * eps`. So `V` is a `K(A,1)`." (Push the rings and the tube outwards to `dSol`.)
3. *4.8.* The statement stays, with "if `eps` is small and `V` is thin enough". In the proof leave out the first sentence, and end so: "So the flow of the smooth field moves each point of `L_1` as near to its path in `J` as we want. This field is now fixed, and its flow is Lipschitz. So for small `eps` it moves each `x` in `L_1'` as near to `J_1(i(x))` as we want."

4.2(b) and (c), 10.3 and Section 11 stay as they are. In 10.3 `V` is chosen after `O`, so `eps` may depend on `O`.

### The three places you named

1. **4.4: you are right, and my number 4 was wrong.** The tube with the rest of the second disc is an annulus from `dQ'` to `y x 1`. The square `3 x [2,3] x 0 x [-1,0]` is glued to it along one edge of `dQ'`, so it stays an annulus. Its new boundary consists of the other three edges of `Q'` and the other three of the square, that is `x`. The common edge has only its two ends in `L_1`, because the rectangle meets `L_1` only in its boundary. So the sentence of version 1 was true too; the reason is now in the text.
2. **4.2(a): not closed,** see above.
3. **End of 7.2: closed.** `p_S` for `S = {v}` is in the interior of `P_1`, `E_v n r` is not empty and a face, and it is in `M_0`. With Proposition 9.2.3 this gives 11.2(c).

### The other changes

| Place | Result |
|---|---|
| 4.1 (levels of `S x [-2,2]`), 4.6, 5.1, constants in 7.2 | closed |
| 4.7, the paragraph on the discs `D_0` (new, by op-knots) | right: at both ends "into `Sol`" turns into "outwards from the tube", and the other direction stays normal; so the identification is the same along `dd` and extends over `d`. With the change of word in the repair |
| 8.2 | closed; as `p_v = 2 psi`, `1/3 <= p_v <= 1` gives `0 < \|w_v\| < rho` |
| 10.1(b), 10.2 | closed; `m(f)` is smooth by the implicit function theorem |
| 10.3 | right: `J J_0^-1 i` is homotopic to `J i` inside `L_#`; "near" then gives the homotopy in `O` |
| 11.2(c) | closed |
| 12.2 | closed; `E` contains `N'` and has index `2^\|M_0\|`, so that many copies of `W'` cover `U/E` |
| 13, list of facts used | closed |

### Section 4 of version 3 as a whole

Asked for separately. I read Section 4 of version 3 from 4.1 to 4.8. I did not count the lists of squares again; they are the same as in version 1, where I counted them.

| Part | Result |
|---|---|
| 4.1, 4.2, Lemma 4.1 with its new first lines | correct |
| 4.3, 4.4 with its new end, 4.5 | correct |
| 4.6 with the new condition on `tau` | correct |
| 4.7, solid tube | **not correct as it stands;** correct with step 1 of the repair |
| 4.7, discs `D_0`, and the definition of `V'` | correct |
| Lemma 4.2(a) | **the proof does not hold as it stands;** the statement that `V` is a `K(A,1)` is right, with step 2 |
| Lemma 4.2(b), (c), orientable | correct, also with the fat tube: they use only `d x [0,1]`, the discs `D_0` and Lemma 4.1 |
| 4.8 | statement correct with "if `eps` is small"; proof with step 3 |

So I can confirm Section 4 with the repair, and not without it.

Version 4 (sha1 39586c0a) differs from version 3 only in one paragraph at the top and one in Section 13. So the same holds for it. The two sentences that I ask to change below are already changed there.

### Two sentences to change

- *Top and Section 13:* the lists of squares of Section 4 were checked by hand by two readers, op-knots and me (24 squares of `Mb`, 20 of `An`, `K_2`, `Sol`, `Sol'`).
- *Section 13, "If one of the two lists had an error, the other could take its place":* I did not check this, and the text gives no reason. Lemma 4.1, 4.4 and 4.5 would have to be proved for the other complex. Better leave it out, or say "might".

### Not judged

"The topological theorem without the list" in Section 13, the remarks on Lean at the top, and the credits.

## Version 5

I compared version 5 with version 4 and read each changed place with the text around it. **The last repair is closed, and with it all findings.**

| Place | Result |
|---|---|
| 4.6, product at distance at least `2 sig` from the edges | right: there `tau = 1` for the two coordinates along `Q`, so only the two others matter |
| 4.7, `eps` before `sig`, the discs, `Sol°`, the fat solid tube | right. `Q_y` and `Q_w` lie on the same side `x_1 = 3` of the unfolded box. The path is changed only at distance less than `eps/4` from its corners, so `Sol°` is `Sol` at the two discs |
| 4.7, "into" and "normal to the solid tube" | right; no use is made of round discs |
| Lemma 4.2(a) | right, statement and proof |
| 4.8 | right: `x` and `i(x)` are at distance at most `const * eps`, the fixed flow is Lipschitz, and it takes `i(x)` near to `J_1(i(x))` |
| 10.3 | right: `O` is chosen before `eps`, `sig` and `V` |

Two wordings, neither of them needed for the proof; both are changed in version 6:

- `eps` is the sign 1 or -1 in Section 1 and in 4.3, and a small number from 4.7 on. (The second use comes from my own proposal.) The letter `xi` is free.
- Lemma 4.2(a), "outwards to `dSol`": better "to `dSol` without the open squares `Q_y`, `Q_w`".

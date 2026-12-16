---
rg: 2
id: explicit-gap-for-linear-systems-from-2v-proof
kind: route
title: Count the equations that each step uses, and notice a hidden sign on half of the space
target: explicit-gap-for-linear-systems-from-2v
requires: [linear-system-of-232-equations-separates-quantum-models, linear-systems-as-yes-no-games-with-unit-payments]
---

**Plan.** Suppose symmetries in `M_d(C)` solve list A or list B up to `ε = 10^-440`. Section 1 makes from them a matrix for each swap of two bricks of depth at most 125, such that all rules for swaps hold up to `δ = 10^-189`. Sections 2 to 5 follow the proof for the lamp group in `notes/short-proof/lamps.tex` as it stood in commit `78e3865458`, called [L] below. Three things are different. Many copies of a move at once now cost a short word instead of a single move. The rooms are columns of one cell. And there is no central sign: a certain swap `c` has trace almost `0`, so it is `-1` on half of the space, and that is enough. All constants are checked in exact arithmetic by `constants.py`.

**Notation.** `|.|` and `τ = tr/d` are normalized, so `|uav| = |a|` for unitary `u, v`. For symmetries `g^h = hgh`. We write `x ≈ y (k)` for `|x - y| ≤ k` times the unit of error that is named. If `h ≈ h' (k)` then `g^h ≈ g^{h'} (2k)`. If `g ≈ g' (k)` then `g^h ≈ g'^h (k)`. *Bricks*, their *depth*, the swap `(a b)` of two disjoint bricks, *admissible* bricks and the six cells are as in `linear-system-of-232-equations-from-2v-proof`, called [E] below.

## 1. From the equations to all swaps

### 1.1 One picture

A picture gives variables for the 15 swaps of six points and some other variables. A word in the 15 swap variables is *null* if the product of the transpositions is 1.

**Lemma 1.** A null word of length `l` in the swap variables of one picture is `1` up to `lU`, where `U = 1100 ε`.

*Proof.* List B. Commuting: `(a b)(c d)` and `(c d)(a b)` are both within `ε` of the variable `(a b)(c d)`, so `2ε`. Three points: `(a b)(b c)(a b)(a c)` can be rewritten to the empty word in 52 steps. Each step uses one equation: it replaces two unknowns of an equation by the third or one unknown by the other two. (The file gives each word up to rotation, reversal and renaming of the points. The set of equations does not change under these, so the steps can be carried out one after another on real words.) The steps are in `derivation.txt`; `deriv.cpp` found them and `verify52.py` checks them. So every rule `(a b)^{(c d)} = (a' b')` holds up to `52ε`. Now let a null word of length `l` be given. Take its leftmost letter `(a 6)` and move it to the right. It passes a letter `(b c)` without 6 by one rule, as `(a 6)(b c) = (b c)(a' 6)`. When it meets a letter `(b 6)`, then either `b = a` and both cancel, or `(a 6)(b 6) = (a b)(a 6)` by one rule, and we go on with the new `(a 6)`. If letters with 6 remain, go on with the next one. No position is passed twice, so this takes at most `l - 1` rules, and at the end no letter contains 6: a single one at the end would move the point 6. Do the same with the points 5, 4, 3. What remains is a power of `(1 2)`. So at most `4(l - 1)` rules are used, and the error is at most `208 l ε`.

List A. For the variable `T = (a b)(c d)(e f)` let `T·(e f)` play the role of `(a b)(c d)`. Then `(a b)(c d) ≈ T(e f)` costs at most 2 uses, one for the equation and one for its order. The three triple swaps that contain `(e f)` have product `(e f)`; this gives the equation of list B for three double swaps in at most 3 uses. To cancel `T(e f)T(e f)` costs one use. In the derivation of 52 steps at most 54 cancellations occur, since each step creates at most two letters. So the rule for three points costs at most `3·52 + 54 = 210` uses, and the error for a null word is at most `4·210·lε`. ∎

From now on the unit of error in 1.2 and 1.3 is `U`. The other equations are used as follows. (H): `(1 2) ≈ (1L 2L)(1R 2R)` and the three similar equations hold up to 1. (C): `(5 6)` commutes up to 1 with `(1L 1R), (1R 2), (1B 1T), (1T 2)`, and `(1x 3)` with `(2y 4)` for `x` in `{L,R}`, `y` in `{B,T}`. (Q): `(1B 1T) ≈ r1·(1LB 1LT)`, `(1L 1R) ≈ r3·(1LB 1RB)`, both `r1` and `r3` commute with `(1LB 3)`, and `(1L 1R)` commutes with `(1B 1T)`, all up to 1. (In list A, (H) costs up to `4ε`; in list B, `ε`.)

### 1.2 The star rules, and level 1

We want symmetries `[x e] = [e x]` for bricks `x` and cells `e` that do not meet `x`. *Level `t` with error `A`* means: they exist for `|x| ≤ t`, for two cells they are the variables `(e f)`, and up to `A`

* (S1) `[x e]^{[e f]} ≈ [x f]` and `[e f]^{[x e]} ≈ [x f]` for different cells `e, f` that do not meet `x`;
* (S2) `[x e]` and `[y f]` commute, if `x, y, e, f` are pairwise disjoint and `e, f` are cells;
* (S3) `[ζη e]^{[ζ p]} ≈ [pη e]` if `|pη| ≤ t`, where `ζ`, `e` and the cell of `p` are three different cells (`p` may be a cell).

**Lemma 2.** Level 1 holds with error `A_1 = 2000 U`.

*Proof.* Let `x` be a half and `x'` the other half in the same direction.

*(1x 2) commutes with the swaps of the cells 3, 4, 5, 6, up to 30.* For swaps of 3, 4, 5 this is a null word of length 4 in the second or third picture. For `(5 6)` and `x = R, T` it is (C). For `x = L, B` use `(1x 2) ≈ (1x' 2)^{(1x 1x')} (4)` and (C) for the three factors: `2·4 + 3 = 11`. Finally `(3 6) ≈ (5 6)^{(3 5)} (4)`, so `(1x 2)` commutes with it up to `2·4 + 4 + 11 + 4 = 27`. The same holds for `(4 6)`.

*Definition.* For `i ≠ j` choose a permutation `σ` of the cells with `1 -> i`, `2 -> j` that is a product of at most two transpositions, `σ = 1` for `(i, j) = (1, 2)` and `σ = (2 j)` for `i = 1`. Let `[ix j]` be the conjugate of `(1x 2)` by this word. Then

(C1) `[ix j]^{[e f]} ≈ [i'x j'] (106)` for all cells `e, f`, where `i', j'` are the images of `i, j`.

Indeed `σ(e f) = κσ'` with a product `κ` of at most three transpositions of 3, 4, 5, 6. This is a null word of length at most 8 in the first picture, so conjugation costs 16, and `κ` costs at most 90.

*Names.* `[1x j] ≈ (1x j) (4)` for `j = 3, 4, 5`, by the second or third picture. `[2x j] ≈ (2x j) (118)` for `j = 3, 4`: by (H) and a null word of length 6 in the fourth or fifth picture `(1x j)^{(1 2)} ≈ (2x j) (8)`; add 4 and 106.

*(S1).* The first form is (C1). For the second, `(2 3)^{(1x 2)} ≈ (1x 3) (4)`. Conjugate with a word `W` of at most three transpositions with `1 -> i`, `2 -> e`, `3 -> f`. By (C1), three times, `[1x 2]^W ≈ [ix e] (318)`, `[1x 3]^W ≈ [ix f] (318)`, and `(2 3)^W ≈ [e f] (8)`. In total `2·318 + 8 + 4 + 4 + 318 = 970`.

*(S2).* Two cells: first picture. A half and a cell: (C1). Two halves of one cell: `(1x 2)` and `(1x' 3)` commute up to 4; conjugate with `W` as before: `2·318 + 2·(318 + 4) + 4 = 1284`. Halves of different cells: `(1x 3)` and `(2y 4)` commute up to 4, by the fourth or fifth picture if `x, y` have the same direction, and by (C) if `x` is `L` or `R` and `y` is `B` or `T`; the other case is the same with the names exchanged. Conjugate with at most four transpositions: `2(424 + 4) + 2(424 + 118) + 4 = 1944`.

*(S3).* If `p` is a cell this is (C1); if `η` is empty it is (S1). ∎

### 1.3 Two ways to a quarter

**Lemma 3.** For different cells `i, ζ, e` and `x` in `{L, R}`, `y` in `{B, T}`: `[ζy e]^{[ζ ix]} ≈ [ζx e]^{[ζ iy]} (12 A_1)`.

*Proof.* First let `i = 1`, `ζ = 2`, `e = 3`, and use the variables. By (H) and null words of length 6 in the sixth and seventh picture, up to 8 each: `(2B 3)^{(1L 2)} ≈ (1LB 3)`, `(2T 3)^{(1L 2)} ≈ (1LT 3)`, `(2L 3)^{(1B 2)} ≈ (1LB 3)`, `(2R 3)^{(1B 2)} ≈ (1RB 3)`. By (Q) and a null word of length 4, `(1LB 3)^{(1B 1T)} ≈ (1LT 3)` and `(1LB 3)^{(1L 1R)} ≈ (1RB 3)`, up to `2 + 1 + 4 ≤ 8`. Also `(1B 1T)` commutes with `(2L 3)` and with `(2R 3)`, and `(1L 1R)` with `(2B 3)` and `(2T 3)`, up to `4 A_1`: write `(1B 1T) ≈ (1B 4)^{(1T 4)} (4)` and use (S2) at level 1 for each factor, with the names; this gives `2·4 + 3(A_1 + 2·4 + 2·118) ≤ 4 A_1`.

*LB:* 16. *LT:* `(1T 2) ≈ (1B 2)^{(1B 1T)} (4)`, so `(2L 3)^{(1T 2)} ≈ (2L 3)^{(1B 2)(1B 1T)} (8 + 4A_1) ≈ (1LB 3)^{(1B 1T)} (8) ≈ (1LT 3) (8) ≈ (2T 3)^{(1L 2)} (8)`. This is at most `5 A_1`. *RB* is the same with the directions exchanged. *RT:* in the same way `(2T 3)^{(1R 2)} ≈ (1LT 3)^{(1L 1R)} ≈ (1LB 3)^{(1B 1T)(1L 1R)}` and `(2R 3)^{(1T 2)} ≈ (1RB 3)^{(1B 1T)} ≈ (1LB 3)^{(1L 1R)(1B 1T)}`, and `(1L 1R)`, `(1B 1T)` commute up to 1. In total at most `10 A_1`.

To get other cells, conjugate with a word `W` of three transpositions. By (C1) and the names each side costs at most `118 + 318 + 2·318`, together less than `2 A_1`. ∎

### 1.4 From level t to level t+1

**Lemma 4.** If level `t ≥ 1` holds with error `A` (for `t = 1`: with `A = A_1`), then level `t + 1` holds with error `89 A`.

*Proof.* The unit of error is `A`. Let `|a| = t + 1`, let `i` be the cell of `a` and `e` another cell. For a cell `ζ ≠ i, e` and an ancestor `p` of `a = pη` with `1 ≤ |p| ≤ t` consider

`[a e] := [ζη e]^{[ζ p]}`.   (1)

**Any two choices of `(ζ, p)` agree up to 20.** *Another cell, the same `p`: 4.* `[ζη e] ≈ [ζ'η e]^{[ζ ζ']} (1)` by (S3). `[ζ ζ'][ζ p] = [ζ p][ζ ζ']^{[ζ p]}` and `[ζ ζ']^{[ζ p]} ≈ [p ζ'] (1)` by (S1), which costs 2 in a conjugation. `[ζ p]` commutes with `[ζ'η e]` by (S2): 1. *From `(ζ, p)` to `(ζ', p')` with `ζ' ≠ ζ` and an ancestor `p'` of `p = p'π`: 4.* By (S3) `[ζ p] ≈ [ζ'π ζ]^{[ζ' p']} (1)`, which costs 2. So conjugate `[ζη e]` with `[ζ' p']`, `[ζ'π ζ]`, `[ζ' p']`, one after another. The first commutes with it by (S2): 1. The second gives `[ζ'πη e]` by (S3): 1. The third gives (1) for `(ζ', p')`. The step can also be made backwards. *All ancestors.* Let `a = (i, u, v)`. Its ancestors are given by the lengths `(k, l)` of their words. If `u` or `v` is empty, any two are comparable. If `|a| ≥ 3` and `u, v` are not empty, each allowed `p` lies above `(1,0)` or `(0,1)`, and both lie below `(1,1)`, which is allowed. So one gets from `p` to any other choice in at most four steps of the second kind, with the cells `ζ, ζ', ζ, ζ', ζ`, and one step of the first kind: `4·4 + 4 = 20`. If `|a| = 2` and `u, v` have length 1, the two choices of `p` agree up to 12 for the same `ζ` by Lemma 3, and `4 + 12 + 4 = 20`.

Fix one choice as the definition of `[a e]`.

**(S1).** Let `|x| = t + 1`, `x = pη`, and `ζ` a cell different from `e, f` and the cell of `x`. First form: `[e f]` commutes with `[ζ p]` (1, costs 2) and takes `[ζη e]` to `[ζη f]` (1). With two changes of the choice this is `20 + 2 + 1 + 20 = 43`. Second form: replace `[x e]` by (1), which costs `2·20`. Then `[e f]^{[ζ p]} ≈ [e f] (1)`, `[e f]^{[ζη e]} ≈ [ζη f] (1)`, and `[ζη f]^{[ζ p]} ≈ [x f] (20)`: 62.

**(S2).** Let first `|x| = t + 1 > |y|`. There is an ancestor `p` of `x` with `1 ≤ |p| ≤ t` that is disjoint from `y`: if `x, y` lie in one cell, they differ at a position `k` in some direction, and the first `k ≤ |y| ≤ t` letters of `x` in this direction will do. Take `ζ` outside the at most four cells of `x, y, e, f`. By (S2) at level `t`, `[y f]` commutes with each of the three factors of (1): `2·20 + 3 = 43`. Now let `|x| = |y| = t + 1`. If they lie in different cells or differ at a position `k ≤ t` in some direction, there are disjoint ancestors `p` of `x` and `p'` of `y` of depth at least 1 and at most `t`. Take different cells `ζ, ζ'` outside the cells of `x, y, e, f` and write `[x e]` with `(ζ, p)` and `[y f]` with `(ζ', p')`. The nine pairs of factors commute by (S2) at level `t`: `2·20 + 2·20 + 9 = 89`. The remaining case is that `x = q0`, `y = q1` are the halves of a brick `q` of depth `t`, because the first difference is at position `t + 1`. Then take `p = q` and the same `ζ` for both; `[ζ0 e]` and `[ζ1 f]` commute: `2·20 + 2·20 + 1 = 81`.

**(S3).** Let `|pη| = t + 1`. If `1 ≤ |p| ≤ t`, this is (1): 20. If `η` is empty, it is (S1). If `p = j` is a cell, write `η = p_0η_0` and `[ζη e]` with the ancestor `ζp_0` and a cell `ζ'' ≠ ζ, j, e`. Then `[ζ j]` commutes with `[ζ''η_0 e]` (1), and `[ζp_0 ζ'']^{[ζ j]} ≈ [jp_0 ζ'']` (1, costs 2): `20 + 1 + 2 + 20 = 43`. ∎

So level `t` holds with error `A_t = 89^{t-1} A_1`.

### 1.5 All swaps

**Lemma 5.** Let level `D` hold with error `A ≥ A_1`. Then there are symmetries `[a b] = [b a]` for all disjoint bricks `a, b` of depth at most `D`, the old ones if `a` or `b` is a cell, such that up to `700 A`

* (R2) `[a b]^{[c d]} ≈ [a' b']` if `a, b` are admissible for `(c d)` and `a', b'` are their images;
* (R3) `[a b] ≈ [a0 b0][a1 b1]` for the halves in each of the two directions,

if all bricks have depth at most `D`.

*Proof.* The unit is `A`. If neither `a` nor `b` is a cell, put `[a b] = [a e]^{[b e]}` for some cell `e` that does not meet `a, b`, and some order of `a, b`.

*Any choice of `e` and of the order gives the same up to 8.* By (S1) `[b e] ≈ [e f]^{[b f]} (1, costs 2)`; conjugate `[a e]` with `[b f]`, `[e f]`, `[b f]`: it commutes with the first (1), goes to `[a f]` (1), and then to `[a f]^{[b f]}`. So `[a e]^{[b e]} ≈ [a f]^{[b f]} (4)`. And `[b e]^{[a e]} ≈ [e f]^{[b f][a e]} (1) ≈ [e f]^{[a e][b f]} (2) ≈ [a f]^{[b f]} (1)`, again 4. Two such steps connect any two choices. If `a` or `b` is a cell, the formula agrees with the old element up to 1 by (S1).

*(R2) if any two of `a, b, c, d` are equal or disjoint.* They meet at most four cells; let `e, f` be two others. If all four are different, `[a b] ≈ [a e]^{[b e]}` and `[c d] ≈ [c f]^{[d f]}`, and nine pairs commute by (S2): `4·8 + 9 = 41`. If `c = b` and `d ≠ a`, write `α, β, γ` for `[a e], [b e], [d e]`. Then `[a b] ≈ α^β (8)`, `[b d] ≈ βγβ` (8, costs 16), and exactly `(α^β)^{βγβ} = (α^γ)^β`. Here `α^γ ≈ [a f]^{[d f]} (4)`, this commutes with `β` (3), and it is `≈ [a d] (8)`. Total `39`. If `{a, b} = {c, d}` there is nothing to show.

*(R2) in the other cases.* Then one of `a, b` is properly contained in `c` or `d`, and `a, b, c, d` meet at most three cells. Let `ζ, θ` be two others. For each brick `g` of `a, b`, with image `g'`, `[g ζ]^{[c d]} ≈ [g' ζ] (19)`: replace `[c d]` by `[c θ][d θ][c θ]` (8, costs 16). If `g = cκ`, these factors take `[cκ ζ]` to `[θκ ζ]`, to `[dκ ζ]`, and the last commutes with it, by (S3), (S3), (S2). The case `g = dκ` is similar, and if `g` is disjoint from `c` and `d` all three commute with it. So `[a b]^{[c d]} ≈ ([a ζ]^{[b ζ]})^{[c d]} (8) ≈ [a' ζ]^{[b' ζ]} (19 + 2·19) ≈ [a' b'] (8)`. Total `73`.

*(R3).* By (H) `(1 2) ≈ (1L 2L)(1R 2R)` up to `U`. In the fourth picture `(1x 2x) ≈ (1x 3)^{(2x 3)} (4U)`, so by the names `(1x 2x) ≈ [1x 2x]` up to `8A + A_1`. Conjugate with at most two swaps of cells to get `[e f] ≈ [e0 f0][e1 f1]` for any cells: by (R2) this costs at most `2·2·73`. On the left side a null word of length at most 6 changes `(1 2)` to `[e f]`. So the error is at most `1 + 6 + 2·9 + 292 ≤ 320`. For bricks `a, b` take cells `e, f` that do not meet them, and conjugate with `[e a]` and `[f b]`: the left side goes to `[a b]` up to `1 + 8`, the right side to `[a0 b0][a1 b1]` up to `4·73`. Total at most `700`. The other direction is the same with the fifth picture. ∎

**We use `D = 125`.** So from now on: *there are symmetries `[a b]` for all disjoint bricks of depth at most 125, and (R2), (R3) hold up to*

`δ = 700·89^124·2000·1100·10^-440 < 10^-189`.

## 2. A swap with trace almost zero, and three moves in one room

**The magic square.** Let `s = (1 2)`, `q = (3 4)`. The last equations are `p·y·py = 1`, `s·p·sp = 1`, `q·y·qy = 1`, `sp·qy·z = 1`, `sq·py·z = -1`, and `sq ≈ s q`. So `q s p y ≈ sq·py ≈ -z ≈ -qy·sp ≈ -q y s p`. Cancel `q`; as `p` commutes with `y`, we can cancel `p` too and get `s y ≈ -y s`. Each step uses an equation or a commutation inside an equation at most twice, so in all at most `30 ε`. Hence `y s y ≈ -s (30ε)`, and `τ(s) = τ(y s y)` exactly, so `|τ(s)| ≤ 15 ε`.

**Rooms.** From now on a brick `(u, v)` without a cell is a brick of cell 1. Let `n = 2^27 - 1`. For `0 ≤ j ≤ n` let `z_j` be the word that consists of `0` and the 27 binary digits of `j`. *Room* `j` is the brick `(z_j, ∅)`. Let

`p_j = [2, (z_j, ∅)]`,   `σ = [1 2]`.

So `p_j` exchanges cell 2 with room `j`. It fixes all bricks in the other rooms.

**Three moves in room 0.** Let `z = z_0` and

`w = [(z0, 0), (z1, 0)]`,  `x = [(z, 0), (z, 1)]`,  `c = [(z0, ∅), (z1, ∅)]`,  `w' = [(z0, 1), (z1, 1)]`.

Then `xwx ≈ w' (δ)` by (R2), `c ≈ w w' (δ)` by (R3), and `w, w'` commute up to `δ`. So

* `c ≈ w x w x`, that is `w x w ≈ c x`, up to `2δ`; `c` commutes with `x` up to `5δ` and with `w` up to `3δ`;
* `|τ(c)| ≤ 3δ + 15ε`, because `(2 3) ≈ (1 2)^{(1 3)}` and `c ≈ ([2 3]^{[2,(z0,∅)]})^{[3,(z1,∅)]}`, by three uses of (R2).

Up to these errors `w` and `x` anticommute where `c = -1`, and this is half of the space.

## 3. Short words

Let `S` be the set of all swaps `[a b]` of disjoint bricks `a = (a_1, a_2)`, `b = (b_1, b_2)` in cell 1 with

(*) `a_1 = b_1`, or none of the words `a_1, b_1` is the beginning of the other,

with first words of length 1, 2 or 3 and second words of length at most 1. There are 42 such bricks, so `|S| ≤ 861`. For a word `z` let `s_z` be the copy of `s` behind `z` in the first direction: `[(za_1, a_2), (zb_1, b_2)]` for `s = [a b]`.

**Lemma 6.** Let `[a b]` be as in (*), with second words of length at most 1 and first words of any length `≥ 1`. Then `[a b] ≈ g_1 ... g_r s g_r ... g_1` up to `rδ`, with `g_1, ..., g_r, s` in `S`, where

* `r ≤ |z| + 1` for `[a b] = s'_z` with `s'` in `S` and `|z| ≥ 1`;
* `r ≤ m - 2` for `[(1h, ∅), (0, ∅)]` with `|h| = m ≥ 2`.

*Proof.* While one of the first words has more than three letters, conjugate with a swap in `S` that makes it shorter by one letter. Write `ē` for the other letter. If `a_1, b_1` begin with the same two letters `e_1e_2`, or are equal, use `[(e_1e_2, ∅), (ē_1, ∅)]`: both words lose a letter. If they differ at the first letter and `a_1 = e_1e_2e_3...` is too long, use `[(e_1e_2e_3, ∅), (e_1ē_2, ∅)]`. If they differ first at the second letter, use `[(e_1e_2e_3, ∅), (ē_1e_2, ∅)]`. In the last two cases `b` is disjoint from both bricks. Property (*) remains. In the case of `s'_z` the first `|z| - 1` steps shorten both words, to at most four letters, and then two more steps suffice. ∎

For each such swap we fix one of these words. The product of its matrices is again a symmetry, and we denote it by the same letter with a hat. So `ŝ_z` is a word of length at most `2|z| + 3` in `S`, and `|ŝ_z - s_z| ≤ (|z| + 1)δ`.

**Lemma 7 (many copies are cheap).** Let `m = 120`, `N = 2^m` and `s` in `S`. There is a word `B_s` of length `64m + 5` in `S`, such that `B_s` is the product of all `ŝ_{1h}`, `h` in `{0,1}^m`, in lexicographic order, up to `10 m N δ`.

*Proof.* Let `s = [a b]`. Let `ψ` stand for the two swaps `[(1e, ∅), (0, e)]`, `e = 0, 1`, and `χ = [(0, ∅), (1, ∅)]`. Conjugation with `ψ` and then `χ` takes a brick `(1eu, v)` to `(0u, ev)` and then to `(1u, ev)`: the first letter behind the `1` moves to the second word. Let `ψ'` stand for the swaps `[(1f, e), (0fe, ∅)]` with `e = 0, 1` and `f` in `{a_1, b_1}`; these are pairwise disjoint by (*). Conjugation with `ψ'` and then `χ` takes `(1fu, ev)` to `(1feu, v)`: a letter moves back, but now behind `f`. So `m` rounds of the first kind and then `m` rounds of the second kind do this, with `h'` the word `h` read backwards:

`(1h a_1, a_2) -> (1 a_1, h' a_2) -> (1 a_1 h, a_2)`,

and the same with `b`. By (R3), `2^m - 1` times, the product in lexicographic order of all `[(1a_1h, a_2), (1b_1h, b_2)]` is `[(1a_1, a_2), (1b_1, b_2)] = s_1`. So `s_1`, conjugated back, is the product of all `s_{1h}`. (`words.py` checks this for all `s` in `S` and `m ≤ 4`.)

*Length.* One round of the first kind has 3 letters. In a round of the second kind the swaps `[(1f, e), (0fe, ∅)]` have first words of at most 4 and 5 letters, so at most 3 steps of Lemma 6 and length 7: together at most `1 + 4·7 = 29`. And `ŝ_1` has length at most 5. Total `2m(3 + 29) + 5`. *Error.* Replacing the letters: `2·4·3mδ + 2δ`. (R3): `Nδ`. Conjugating each of the `N` factors by `8m` swaps: `8mNδ`. Passing to the hats: `N(m + 2)δ`. Total at most `10mNδ`. All bricks have depth at most `1 + 3 + 120 + 1 = 125`. ∎

**Commutation.** For `h ≠ h'` and `s, s'` in `S`, `ŝ_{1h}` and `ŝ'_{1h'}` commute up to `4(m + 2)δ + δ ≤ κ := 5mδ`.

## 4. Copies are free

**Lists.** We use the lists of [L, section 2]: finite families `Z` of matrices with `|Z|^2 = Σ|z_i|^2`; *bounded* if `Σ z_iz_i* ≤ 1` and `Σ z_i*z_i ≤ 1`; *full* if both are 1; *mixtures*, *products*, *symmetric* lists, and *pieces*. A unitary `g` acts by `gZ = (g z_i g*)`. If `|g - g'| ≤ k`, then `|gZ - g'Z| ≤ 2k` for bounded `Z`, however long `Z` is. Let

`E(Z)^2 = Σ_{s in S} |sZ - Z|^2`.

If `b` is a word of length `l` in `S`, then `|bZ - Z| ≤ l E(Z)` exactly.

**Lemma 8.** Let `q = 10^34`. There is an average `Λ` of words in `S` such that for all bounded `Z` and all `r` in `S`

`|r_0 Λ Z - Λ Z| ≤ ρ E(Z) + ω`,   `|ΛZ - Z| ≤ K E(Z)`,

with `ρ = 1.6·10^-13`, `K = 4·10^72` and `ω = 10^-113`.

*Proof.* For `h` in `{0,1}^m` and `s` in `S` let `P_h^s` be the product of `(1 + ŝ_{1h'})/2` over all `h' ≠ h`, in a fixed order, as an operator on lists. Fix `s` and write `a_h` for the action of `ŝ_{1h}`; it is exactly an orthogonal involution.

*First step.* `Σ_h |P_h^s(1 - a_h)Z|^2` is almost at most `|(1 - B_s)Z|^2`. For a list `y` split `y` into `(1 + a_h)y/2` and `(1 - a_h)y/2` for the first `h`, then both parts for the second `h`, and so on. The squares of the lengths of all `2^N` parts add up to `|y|^2`, exactly. Let `Q_h` be the product that leads to the part with the sign `-` at `h` only. So `Σ_h |Q_h y|^2 ≤ |y|^2`. Take `y = (1 - B_s)Z`. We compare `Q_h(1 - B_s)Z` with `P_h^s(1 - a_h)Z`. Both are averages of words that act on bounded lists, so we may use the commutation above, at a cost of `2κ` for each exchange. First, `B_s` is the product of all `a_{h'}`, up to `2·10mNδ = 4Nκ`. Bring each `a_{h'}` next to its factor in `Q_h`, where it becomes the sign: at most `N·2N` exchanges. So `Q_hB_sZ ≈ -Q_hZ` up to `4Nκ + 4N^2κ`. Second, move the factor `(1 - a_h)/2` in `2Q_hZ` to the right end: at most `2Nκ`. So the difference is at most `E_1 := 4N^2κ + 6Nκ`, and

`(Σ_h |P_h^s(1 - a_h)Z|^2)^{1/2} ≤ (64m + 5)E(Z) + N^{1/2}E_1`.   (2)

*Second step: all `s` at once.* This is Detail G of [L]. Let `M_h` be the average of the `P_h^s` over `s` in `S`, and `R_h = (1 + M_h + ... + M_h^{q-1})/q`. For a unit vector `v` and `v' = R_h*v` we have `|(1 - M_h*)v'| ≤ 2/q`, and since the `P_h^s` do not increase lengths, the average over `s` of `|v' - (P_h^s)*v'|^2` is at most `2 Re<v', (1 - M_h*)v'> ≤ 4/q`. So `|R_h(1 - P_h^s)| ≤ ϑ := 2(|S|/q)^{1/2}` as operators, for each `s`.

*Third step.* Let `W_h` be the word of Lemma 6 for `[(1h, ∅), (0, ∅)]`; it moves the copy behind `1h` to the copy behind `0`. So `r_0W_h ≈ W_hr̂_{1h}` up to `(2(m - 2) + 1 + m + 2)δ ≤ 3mδ`. Let `Λ` be the average of `W_hR_h` over `h`. In `R_h` only copies behind other words `1h'` occur, in words of at most `qN` letters `ŝ_{1h'}`. So for `r = s`

`(1 - s_0)ΛZ ≈ avg_h W_hR_h(1 - a_h)Z`   up to `6mδ + 2qNκ`.

Since `R_h = R_hP_h^s + R_h(1 - P_h^s)` and `|(1 - a_h)Z| ≤ (2m + 5)E(Z)`, each term has length at most `|P_h^s(1 - a_h)Z| + ϑ(2m + 5)E(Z)`. By (2) and Cauchy-Schwarz the average is at most

`((64m + 5)/2^60 + ϑ(2m + 5)) E(Z) + E_1`,

and `7685/2^60 + 2(861/10^34)^{1/2}·245 < 1.6·10^-13`. The error is `E_1 + 6mδ + 2qNκ < 10^-113`.

*The second inequality.* `Λ` is an average of words of at most `2m - 3 + (q - 1)(N - 1)(2m + 5) < 4·10^72` letters in `S`. ∎

## 5. The fair game between cell 1 and cell 2

**The score.** We use [L, section 3 and Details C, D]: the score `m_X(D)` of a full symmetric list `X` against a list `D`, with these properties. (a) It does not change if a unitary acts on both. (b) `m_X(D) + m_D(X) = 1` for full symmetric lists. (c) For a mixture in the place of `D` the score is at least the average score; for a mixture in the place of `X`, and `D` full and symmetric, it is at most the average. (d) `|m_X(D) - m_X(D')| ≤ 2|D - D'|` for lists of the same length with `|D|, |D'| ≤ 1`. These are statements on matrices of any size, without any group.

**The winner.** Let `α = 10^-91`, and let `C` be the set of full symmetric lists `X` with `E(X) ≤ α`. It contains the list `(1)` and is closed under mixtures, and `σ^2 = 1` exactly. So the lemma on the winner in [L, section 6] applies word by word: *there is `X` in `C` with `m_X(σD) ≤ 1/2` for all `D` in `C`.* This is the only place where we use that the matrices have finite size. Fix this `X`.

**Lemma 9 (leave one room out).** Let `1 ≤ i ≤ n`.

(i) `|w p_iX - p_iX|` and `|c p_iX - p_iX|` are at most `59α + 60δ < 10^-88`.

(ii) Let `Δ` be a symmetric mixture of products of at most three factors, each of them `(x)` or `p_jX` with `1 ≤ j ≤ n`, `j ≠ i`. Then `p_iΔ` is, up to rotation, within `1/n` of `σD` for some `D` in `C`.

*Proof.* (i) `p_i` fixes the bricks in room 0, so `p_iwp_i ≈ w (δ)`. And `w` is the copy behind `z_0` of a swap in `S`, so `|w - ŵ| ≤ 29δ` for a word `ŵ` of length at most 59. The same holds for `c`.

(ii) *The energy on the other side.* Let `s` in `S`. By (R2), three times, `(σsσ)p_ip_j ≈ p_ip_j s_{z_i} (3δ)`: `σ` moves `s` to cell 2, `p_i` moves it to room `i`, and `p_j` fixes it, as `i ≠ j`. Let `z_i = 0i'`. By Lemma 6 `s_{i'}` is a word of length at most `2·27 + 3 = 57` in `S`, up to conjugations by (R2). The same steps for the copies behind `0` show that `s_{z_i}` is the same word in the `r_0`, `r` in `S`, up to `28δ`. So by Lemma 8

`|(σsσ)p_ip_jΛX - p_ip_jΛX| ≤ 57(ρα + ω) + 62δ`.

For the factor `(x)`: `p_i(σsσ)p_i ≈ s_{z_i} (2δ)` commutes with `x` up to `δ`, since `x` lives in room 0. So `σsσ` moves `p_i(x)` by at most `5δ`. Let `Δ'` be the list `p_iΔ` with `ΛX` in the place of `X`. It is bounded, and since there are at most three factors,

`|p_iΔ - Δ'| ≤ 3Kα ≤ 1.2·10^-18`,   `E(σΔ') ≤ 3·861^{1/2}(57(ρα + ω) + 62δ)`.

*Making it full.* This is Detail H of [L]. Let `η = 1/(8n^2)`. Mix `Δ'` with its adjoint, so that it is symmetric, multiply it with `(1 - η)^{1/2}` and add one matrix. The result is `σD` with `D` full and symmetric, `E(D) ≤ (1 + η^{-1/2})E(σΔ')`, and its distance from `p_iΔ` is at most `γ + η + (η + 2γ)^{1/2}` with `γ = 3Kα`. Here `γ ≤ η/2`, so the distance is less than `1/n`. And `(1 + η^{-1/2})·3·861^{1/2}·57·ρ < 0.4`, and the terms with `ω` and `δ` are much smaller than `α`. So `E(D) ≤ α`. ∎

**The upper bound.** Let `Y` be the mixture of `p_1X, ..., p_nX` with equal probabilities, and `H` the mixture of `Y`, `YxY`, `YYY` with equal probabilities. As in [L], leave out `p_iX` from `Y` and call the result for `H` `H^(i)`. This changes `H` by at most `3(2/n)^{1/2}`. By (a), Lemma 9 (ii), (d) and the choice of `X`, `m_{p_iX}(H^(i)) = m_X(p_iH^(i)) ≤ 1/2 + 2/n`. So `m_{p_iX}(H) ≤ 1/2 + 2/n + 6(2/n)^{1/2}`, and by (c)

`m_Y(H) ≤ 1/2 + 2/n + 6(2/n)^{1/2} < 1/2 + 0.0008`.   (3)

## 6. A sign on half of the space is noticed

**Proposition 10.** Let `w, x, c` be symmetries in `M_d(C)`, for any `d`, and `Y` a full symmetric list. Let `ε_1 = 10^-6`, and suppose that

`|wYw - Y|, |cYc - Y|, |wxw - cx|, |cx - xc|, |cw - wc|, |τ(c)|` are all at most `ε_1`.

Let `H` be the mixture of `Y`, `YxY`, `YYY` with equal probabilities. Then `m_Y(H) ≥ 1/2 + 1/1000`.

*Proof.* Let `e = (1 - c)/2`, a projection with `τ(e) ≥ 1/2 - ε_1/2` and `ec = -e`. The commutators of `e` with `Y`, `x`, `w` have length at most `ε_1/2`, and `|e(wxw) + ex| ≤ ε_1`, because `ecx = -ex`.

Let `v_h` be the pieces of `Y`, `a_h = |v_h|^2`, and `q_{ih} = a_i/(a_i + a_h)`. Let `F` be the best rule for `Y` against `Y`, so `F_h(v_i) = q_{ih}v_iv_h`, and `B` the best rule for `H`. The size of a rule is `||Φ||^2 = Σ_h a_h|Φ_h|^2`. By [L, formula (hide) and Detail E], with `L_φ` for left multiplication,

`Σ_φ (Σ_{i,h} |B_h(φv_i) - φF_h(v_i)|^2 + ||BL_φ - L_φF||^2) = 3(m_Y(H) - 1/2)`,   (4)

where `φ` runs through the three full lists `(1)`, `(v_lx)_l`, `(v_lv_j)_{l,j}`. Let `β^2, γ^2, κ^2` be the three parts. Write `eΦ` for the rule `u -> eΦ(u)`.

**Step 1: `||eF|| ≤ β + γ + 2ε_1`.** Let `φ` run through `(v_lx)_l`, and let `M = (eFL_φ)_φ` and `M' = (eL_φF)_φ`. As in [L], `||M|| = ||eF||` and `||M - M'|| ≤ β + γ`. Let `θ` be the map `y -> wyw` on all outputs. On the orthonormal matrices `v_i/a_i^{1/2}` the values of `a_h^{1/2}F_h` are `ζ_{ih} = t_{ih}v_iv_h` with `0 ≤ t_{ih} ≤ 1/2`, so `Σζζ* ≤ 1/4`, and `θ` moves the list `(ζ_{ih})` by at most `ε_1`.

`θM ≈ M`: `w(eζ)w` differs from `e(wζw)` by at most `ε_1/4`, so the error is at most `1.25ε_1`.

`θM' ≈ -M'`: the values are `e v_l x ζ`. We have `w e v_l x ζ w ≈ e(wv_lw)(wxw)(wζw)`, up to `ε_1/4`. Replace `wv_lw` by `v_l`: `ε_1/2`. Replace `wζw` by `ζ`: `ε_1`. Move `e` to the right of `v_l`: `ε_1/4`. Replace `e(wxw)` by `-ex`: `ε_1/2`. Move `e` back: `ε_1/4`. Total `2.75ε_1`.

So `||M + M'|| ≤ ||θ(M - M')|| + 4ε_1 ≤ β + γ + 4ε_1`, and `2||M|| ≤ ||M - M'|| + ||M + M'||`.

**Step 2: a small rule cannot guess well.** Let `t^2 = Σ_{l,j,i,h} q_{hl}^2q_{ih}^2 |e v_lv_jv_iv_h|^2`. Then `t ≤ ||eB||/2 + κ`. This is the first aim in [L, Step 3] with `eB_h` in the place of `B_h`: for each `h` and each matrix `u`, `Σ_{l,j,i} q_{hl}^2|<u, v_lv_jv_i>|^2 ≤ (a_h/4)|u|^2`, so `Σ q_{hl}^2|eB_h(v_lv_jv_i)|^2 ≤ ||eB||^2/4`; and the matrices `e(B_h(v_lv_jv_i) - q_{ih}v_lv_jv_iv_h)` have squares with sum at most `κ^2`.

Read the products backwards: `|e v_lv_jv_iv_h| = |v_hv_iv_jv_l e|`. Rename, and move `e` from the right end to the left end, which costs at most `4·ε_1/2`. So `(Σ q_{lh}^2q_{jl}^2 |e v_lv_jv_iv_h|^2)^{1/2} ≤ t + 2ε_1`. Since `q_{hl} + q_{lh} = 1`, we have `q_{jl}q_{ih} ≤ q_{hl}q_{ih} + q_{lh}q_{jl}`. Move `e` to the middle, which costs at most `ε_1`:

`T := (Σ_{l,j,i,h} q_{jl}^2q_{ih}^2 |v_lv_j e v_iv_h|^2)^{1/2} ≤ 2t + 3ε_1`.

On the other hand put `Q = Σ_{i,h} q_{ih}^2 v_iv_h^2v_i`. Then `T^2 = τ(eQeQ) = |eQe|^2 ≥ τ(eQ)^2/τ(e)` by Cauchy-Schwarz. And `τ(eQ) = Σ q_{ih}^2|e v_iv_h|^2 =: a^2`. Let `a'^2` be the same sum with `q_{hi}` in the place of `q_{ih}`. By adjoints and renaming, `a'^2 = Σ q_{ih}^2|v_iv_h e|^2`, so `a' ≤ a + ε_1`. As `q^2 + (1 - q)^2 ≥ 1/2` and `Σ|e v_iv_h|^2 = τ(e)`, we get `a^2 + a'^2 ≥ τ(e)/2`, hence `a ≥ τ(e)^{1/2}/2 - ε_1`, and `T ≥ a^2/τ(e)^{1/2} ≥ τ(e)^{1/2}/4 - ε_1 ≥ 0.17677 - 2ε_1`.

**Conclusion.** `||eB|| ≤ ||eF|| + β ≤ 2β + γ + 2ε_1`. So `0.17677 - 2ε_1 ≤ 2t + 3ε_1 ≤ ||eB|| + 2κ + 3ε_1 ≤ 2β + γ + 2κ + 5ε_1`. By Cauchy-Schwarz `(2β + γ + 2κ)^2 ≤ 9(β^2 + γ^2 + κ^2) = 27(m_Y(H) - 1/2)`. So `m_Y(H) - 1/2 ≥ (0.17677 - 7ε_1)^2/27 > 1/1000`. ∎

## 7. The end

*Item 1.* By Lemma 9 (i) and section 2, `w, x, c` and `Y` satisfy the assumptions of Proposition 10. (For the mixture `Y` the squares of the errors average.) So `m_Y(H) ≥ 1/2 + 0.001`. This contradicts (3). So no symmetries in `M_d(C)` solve list A or list B up to `10^-440`. The exact solutions are in `linear-system-of-232-equations-separates-quantum-models`.

*Item 2.* `v_inf = 3312` is item 4 of `linear-systems-as-yes-no-games-with-unit-payments`. Suppose that some symmetries in matrices give the game a value of at least `3312 - η` with `η = 10^-900`. By item 3 there, `|X_jX_k - sX_i|^2 ≤ 90η` for each equation `x_ix_jx_k = s` of list B, and the same for the other two ways to solve it. So `X_iX_jX_k` differs from `s` by at most `(90η)^{1/2}`, and two unknowns of one equation commute up to `2(90η)^{1/2} < 10^-440`. This contradicts item 1. So every value is less than `3312 - 10^-900`. ∎

## Constants

| Constant | Value | Where |
|---|---|---|
| `ε` | `10^-440` | error of the equations |
| `U`, `A_1`, `A_t` | `1100ε`, `2000U`, `89^{t-1}A_1` | section 1 |
| `D`, `δ` | `125`, `< 10^-189` | rules for swaps |
| `n` | `2^27 - 1` | rooms |
| `m`, `N` | `120`, `2^120` | copies |
| `|S|`, `q` | `≤ 861`, `10^34` | section 4 |
| `ρ`, `K`, `ω` | `1.6·10^-13`, `4·10^72`, `10^-113` | Lemma 8 |
| `η`, `α` | `1/(8n^2)`, `10^-91` | section 5 |

`constants.py` checks in exact arithmetic all inequalities between them that are used. There is a factor of more than `10^8` to spare in `δ`.

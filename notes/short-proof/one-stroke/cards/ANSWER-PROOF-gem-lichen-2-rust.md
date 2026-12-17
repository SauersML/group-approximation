**correct.** Text read: PROOF-gem-lichen-2.md, sha1 75bb88a598fbf5b800a8ac296c80a5e28591fe17 (seven programs; copy in gem-rust/read-75bb.md). Reader: gem-rust. I first read 6f082625 completely, then this version.
No step fails. One line must be added because z left S (A below, one half sentence). The other remarks are for the reader's comfort. No number changes.

## A. New in this version: (2) no longer says that s_k commutes with z_0
Lemma 2 says "by (2) only the factors L_k X in C_k feel s_k". C_k contains P_I, so this needs: s_k commutes with z_0 for k >= 1. With z in S this was the case t = z, j = 0 of (2). Now z is not in S and (2) gives only
"z_0 commutes with p_j for j >= 1". The fact is true, the two moves live in different rooms. Write: **"z_0 commutes with p_j and s_j for j >= 1."**
The rest of the change is right: (z_+)_+ = i f z_+ f i and z_0 = z_+ e z_+ e^-1 use only z_+, which is in S; 7(25 + 1/8) = 175.9 < 201; ten generators.

## B. The four places
1. **"Y is full up to o(1)": right**, and the new argument with one more matrix is better than an estimate. r = root of 1 - B is self-adjoint, Y with r is exactly full and symmetric, |r|^2 = 1 - |Y|^2 = o(1), and r stands at each of the three
   places with probability |r|^2. "Adding up over v1" in the last bullet is covered in the same way: what is missing is sum |r v2 x_I v|^2 <= |r|^2.
2. **The sentence after (6): right.** The changed list is Y(g° - m')Z, of length <= |g° - m'|. For weights one more inequality is used without being written: for lists A, B paired member by member
   sum | |a|^2 - |b|^2 | <= |A - B|(|A| + |B|). It does not see the heights, so infinitely many heights cost nothing. It is also where 4n^(-1/2) comes from (2n^(-1/2) times 2).
3. **(7) with W: right and exact.** Only "W is the adjoint of z_0.", the parallelogram law and |Wr| <= |r| are used, no involution. In Lemma 3 x_I is used only as something that makes nothing longer.
4. **The filler with s°: right.** In an eigenbasis of D the entries are s_ij(y_j - y_i) and s_ij(d_j - d_i). True for any matrix s°. Slope 1/(2 sqrt h) times 2b is b/sqrt h.

## C. Section 2 on average
**Right.** |m|_new = |m|_old/|p|_old for m = pmp, and |p|_old >= |c^ - 1|_old/2 - o(1) stays away from 0 on your subsequence. So the constant is 1/|p|_old. Also |[g^, 1-2p]| <= |[g^, c^]| + 2|c^ - (1-2p)| -> 0 in this norm.
Worst case: |pmp|_new <= ||m||, constant 1.

## D. The rest, recomputed
- *Hotel*: (1)-(4) by hand, signs included. *Lemma 1*: the error for one s is (6n + n^2/2)aC^2E^2 <= 7n^2 aC^2E^2 = E^2/8. The order n, C, a, q, then term and list, is sound.
- *Lemma 2*: |s_k.C_k - C_k| <= 2|s_k.L_kX - L_kX| gives the 4/n; (1 + 1/h)804/n = 0.0812 < 0.09. Brouwer's set is compact, convex, not empty, and is mapped into itself.
- *Lemma 3 and heights*: N/2 for each term. Members of X' of height <= j have parents of height <= j-1, whose form is Q_j. y has height 0 and never wins, so it may be dropped.
- *Lemma 4*: every step. *The end*: 9/32 + 8/32 = 17/32 and 0.99(17/32 - 0.004) = 0.5220 > 1/2.
- *The new note on finite size* is right: Q_j climbs to Q and Q has finite total weight, so by monotone convergence the weights of all heights add up in any dimension. Only the fixed point needs finite size.
- *By machine* (gem-rust/check_lichen2.py, one second): (1)-(4) and A on 40 random states, rooms up to 4; (6), the half step of Lemma 3 and the filler with random 3 x 3 contractions that are not unitary; Lemma 4 on lists of
  matrix units. No violation. Small random tests: they support the reading and prove nothing.

## E. For the reader, one line each
1. After (6): **g.(uv) = (g.u)(g.v) + o(1) on products of bounded lists, as g°*g° -> 1.** Used in Lemma 2 ("only the factors feel") and for P_I in the end, written nowhere.
2. The zeros in Y_k get the height of the member they replace. Otherwise "member by member with equal heights" has no meaning for j = k.
3. "Without any one of the first, second and fourth this proof stops": it stops without the third too. Lemma 2 needs 804(1 + 1/h)/n < 1, so n > 81204. Say "any one of the four".
4. h is 1/100 and also the height, side by side in section 4 and in the end. Also t (lamp, move, sign), N (Lemma 1, Lemma 3), v (list, member), m (matrix, bijection, m_g). At least h should change.

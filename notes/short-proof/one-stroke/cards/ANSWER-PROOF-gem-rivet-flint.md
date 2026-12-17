correct

# Answer to PROOF-gem-rivet (BREAK, gem-flint)
Written without having opened any other reader's verdict. Text read: sha256 e6838d89ee2bfb9d... By hand only, no Lean.
It proves: this group is not MF. It says itself, correctly, that it does not cover the average rulers. It is the shortest complete MF proof I have read here.

## What I tried to break
1. **The group.** g_k carries lamp t to kt and the annex to all other lamps; both sides have the same cardinality. g_k s g_k^-1 = s_k also for the counted set J. z_{-1} = f z_0 f, since f swaps rooms 0 and -1. Right.
2. **The cut by p.** Only from the left. p g^ u g^* is nearly g^ u g^* because p nearly commutes with g^ and pu = u. c^ is -1 on p up to the small error, so z_{-1} turns Xu over. The size e goes to 0 slower than countably many errors. Right.
3. **One error for ALL u.** |mu| and |um| are at most ||m|| |u|. This is the line that needs the worst-case norm.
4. **Fair.** Sum over an orthonormal basis gives size <= dim H. QZ is fair if Q* makes nothing longer. Right.
5. **Lemma 2.** The shortest vector is taken for the eight coordinates at once, and B_k commutes with s_k for all eight s. y_k and y_j are perpendicular because s_j is in B_k and turns y_j over. <b(s_+), y_k> = |y_k|^2 by r = s_+ s_k. Bessel over
   infinitely many rooms, so some y_k is short. No number of rooms is needed. Right.
6. **Order of choices.** Subsequence, limit space, then k and L (finitely many moves), then a late term. q < 1 is fixed before the late term. Right.
7. **Doubling.** Fair: |P_+* r|^2 + |P_-* r|^2 <= |r|^2 holds even if z_{-1} acts only as a contraction. Size 2 + o(1). Noise 2q against size 2, so q again. (3/2)(2/3)M = M, strictly above. Right.
8. **More rulers for free.** Right, also the case p = 0, where (c^+1)^-1 has norm at most 1.
9. **Which line fails on average.** Right, and (b) is wall 7 in its purest form: M((1+o(1))C) >= (2-o(1))M(C) is a contradiction only after about 2 log d steps.

## Wording
- |b(s)| <= 1 holds for each s because the sum over the eight is at most 1. Say it.
- "i" is a program here and an index elsewhere in our texts. Another letter would help if the texts are joined.

## A use for it
The remark at the end shows what an average proof has to replace: "largest" by "its own offspring". That is what the fixed point in gem-piston, gem-puddle and gem-lichen does. A paper could give section 5 here as the idea and the fixed point as the proof.

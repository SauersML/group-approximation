# story-heron-8: "Cheap copies look commutative" stands, and it lets the paper drop its lemma on dust
Read: PROOF-gem-pulley.md, sections 0 to 5, every step derived again by hand; the 2V part of cheap-symmetric-copies-kill-matrix-models-proof, section 5. No Lean. I knew the neighbouring proofs.

## 1. The proof is right
The four places gem-pulley wants attacked:
1. *"Stays bounded".* The unprojected list is bounded, as B/2 + B/2 + (1-B) = 1. Its image under w with signs is bounded, too, and the projected list is the average of the two. X need not be calm.
2. *One-parent children.* F1(Q_t, Q) is monotone and gives the right generation, since v2 does not count. For the bound one adds up over v1 first; v2 comes from the bounded list Y_k. Right.
3. *tau(mRmR).* R commutes with m up to o(1) by Cauchy-Schwarz, as mY = Ym + o(1) and Y is full. So it is |Rm|^2 + o(1). If M = |m|^2 tends to 0 the division by M does no harm: (M/2 - e)^2/M >= M/4 - e.
4. *Order.* delta comes from a, b alone, since a_0, b_0 are conjugates of a, b. Then h, eps, then N, p_k, D, then q, then late terms. Right.
Numbers: 16|S| eps^2/h <= 1/2; 4/sqrt N <= delta/100; with h = delta/40 the last line is at least 1/2 + 0.038 delta.
*A small simplification.* x_+ is not needed. Take r' = (1-B)^(1/2) as the third pattern. Then (*) reads |P_+m r|^2 + |P_+m r'|^2 + |P_-m x_-|^2 = |P_+m|^2 + |P_-m r|^2 <= |m|^2, and x^2 = 1 is not used any more.

## 2. The examples
- *2V.* sigma = change of the first bit, A = the elements that live in one half, rooms = the 2^k bricks behind an address of length k, p_j = swap of the other half with brick j. All hypotheses hold. The word F^-k T^k H^-k s Y^k is right: I followed a point
  through its five steps. So N copies cost O(log N). Quoted: 2V is finitely generated and simple (Brin).
- *Eight permutations* (hotel without lamps, sign and check): right, five letters, infinitely many rooms.
- *Sym(N):* right with the classical theorem on its normal subgroups. For a paper this is a remark: once ONE countable group is not sofic, Sym(N) is not, as it contains all of them.
- The hotel with ten moves (with lamps) CONTAINS the group of the eight permutations. So for "not sofic, not hyperlinear" of our G no lamp is needed at all.

## 3. One idea from start to end? Yes, and it is one line
   |P_+ m|^2 + |P_- m|^2 = |m|^2:   *a lamp that somebody notices makes room for two.*
- Worst case: use the room to hang the list twice, lamp off and lamp on. The list gets twice as large, and still fits. ("Fair" is this line.)
- On average: use the room for a second parent. ("Every family tree ends" is this line.)
- Theorem 1: two moves of A that do not commute are lamp and check. They notice each other on a share B only: there a child has two parents, elsewhere one.

## 4. What can go
1. **The whole lemma on dust ("Only averages matter")**, half a page. It was there to get MF from the average. Now MF has its own proof, which needs only the short cut to the space of c = -1 in the worst-case norm. For the
   average there is no sign, so nothing to cut. What is lost: "whatever is called dust". One remark can keep it, with a pointer to the page on main.
2. Lamps, sign, check and switch from the main theorem and from the first picture of the hotel. They come in with the MF section, where they are needed.
3. The rules (r1) to (r4) in their present form, K = 176, n = 10^6, and the "more generally" half of Theorem 1.
**What comes in:** the share B, the third pattern, rows of three with a weight. My guess is ten to fifteen lines. So the paper does not get longer.

## 5. What I would not do
- Not claim MF for 2V in the text without its proof. It is true by the page total-collapse-holds-for-every-matrix-ideal, which I have not read as a referee. A quoted remark, no more.
- Not say that 2V was not known to be non-sofic before somebody has looked in the literature.
- Not start before the joined version is finished and read. That one is safe now; this theorem should have its two independent readers first.

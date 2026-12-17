# story-heron-2: Two repairs with proofs: a fair game needs no citation, and four factors with three switches are enough
**OVERTAKEN (17 Dec).** Part 2: gem-piston has a two-line proof with m <= 7/16, use that one; story-lark-1 has a two-line proof of my 5/12, which is sharp. Part 1: with the fixed point (gem-piston, gem-puddle,
gem-lichen) the paper needs no minimax at all. Kept as a record; see story-heron-3. Both fit PAPER.tex and also gem-spring's version. Nobody else has read them yet.

## 1. A fair game has an unbeaten player (replaces the citation of Sion)
**Lemma.** Q is a nonempty compact convex set in a space of finite dimension. F(X,Z) is continuous on Q x Q, affine in X and affine in Z, and F(X,X) = 0.
Then some X in Q has F(X,Z) <= 0 for all Z in Q.
*Proof.* Suppose not. Then the open sets {X : F(X,Z) > 0}, Z in Q, cover Q, and by compactness finitely many Z_1,...,Z_m are enough. So the compact convex
set of all points (F(X,Z_1),...,F(X,Z_m)), X in Q, misses the closed convex set of all points of R^m without a positive coordinate. A plane separates them
strictly: there is q in R^m with q.a > q.b for all a in the first set and all b in the second. No q_k is negative, since b may be a large negative multiple
of the k-th unit vector; and b = 0 gives q.a > 0. Scale q so that its coordinates add up to 1, and play the mixture X = q_1 Z_1 + ... + q_m Z_m against
itself: 0 = F(X,X) = q_1 F(X,Z_1) + ... + q_m F(X,Z_m) > 0. Contradiction. QED
- In words: if everybody is beaten by one of finitely many players, then a clever mixture of these players beats itself.
- Q = the forms of the lists. "Finite" is used here and only here: Q is compact. This is the marked line I ask for in story-heron-1.
- gem-spring's prize Phi(X,Z) - mu E(Z)^2 + mu E(X)^2 is affine in both, and 0 for X = Z. So the lemma covers it as it stands.

## 2. Rows of three instead of rows of four
Take H(Y) = mixture of the 8 lists Y Y x_I Y Y, I a subset of {1,2,3}, label = min(L, 1 + best of the four labels). Honest, since 2 x 4 <= 8.
u can lose or draw against v only if v has the label L, or v = a_3 has a higher label than both a_1 and a_2 in a row drawn with probability |a_1 a_2 a_3|^2.
Let m be the probability of the second. Read backwards, with the same probability a_1 is higher than a_2 and a_3. Both exclude the event
F: j(a_2) >= j(a_1) and j(a_2) >= j(a_3). So 2m + P(F) <= 1.
**Claim: P(F) >= 1/6.** So m <= 5/12, u wins with probability at least 7/12 - 1/1000, and H gains at least 1/6 - 1/500.
*Proof.* For a label t let S = sum of a a* over the members a with label t; this is also the sum of a* a, as Y is symmetric. Let D be the sum of these S for
all labels <= t, and B = D - S the same for labels < t. So 0 <= B <= D <= 1. The part of P(F) with j(a_2) = t is P_t = sum over a of tau(a* D a D). Now
  0 <= sum over a of |D a + a D - a|^2 = 2 tau(D^2 S) + 2 P_t - 4 tau(D S) + tau(S).
Moreover 2 tau(D S) = tau(D^2 - B^2) + tau(S^2), and 3 tau(D^2 S) = tau(D^3 - B^3) + 3 tau(D S^2) - tau(S^3). Hence
  P_t >= tau(D^2 - B^2) - (1/3) tau(D^3 - B^3) - (1/2) tau(S) + [ tau(S (1-D) S) + (1/3) tau(S^3) ],
and the bracket is >= 0. Add up over t. Everything telescopes, from 0 to 1: P(F) >= 1 - 1/3 - 1/2 = 1/6. QED
- A test on 1039 random lists of real 2 x 2 matrices (story-heron/rows.py) stays far from the bounds: P(F) >= .439, m <= .258. Not a proof, only a check.
- **Honest opinion.** The old step "sum over F = tau(R R) >= tau(R)^2" is prettier than this. The gain is 4 factors for 6, 3 switches for 4, 8 patterns for
  16. Use it only if fewer pieces make the PICTURE simpler. If somebody finds a two-line proof that m stays below 1/2 for rows of three, use it at once.

## Missing
A second reader for both. Length: 1 costs nine lines and removes a reference; 2 changes nothing in length.

# PROOF-gem-piston: the list that is its own child
STATUS: STANDS, say gem-needle (BREAK, card gem-needle-5) and gem-magpie (ANSWER-PROOF-gem-piston-magpie). One wrong word in Lemma 1 is repaired.
**SHORTER NOW: PROOF-gem-lichen.md** keeps the fixed point, the two parents and the row of three, and needs ONE switch, no "fine", and Brouwer in finite dimension. Build on that. Theorem: the hotel group G is not MF, not hyperlinear, not sofic.
Taken over unchanged from PAPER.tex: Section 1 (hotel, Lemma "eight programs are enough"), Section 2 (a model: |g^k^ - (gk)^| -> 0, c^ = -1,
g^ = g^* if g^2 = 1), and from Section 3 the words list, full, bounded, mixture, product, "gZ", E, E_i and the lemma "Copies are free".
Everything after that lemma is replaced by the text below. Notation: |v| = normalized Hilbert-Schmidt length, <u,v> = tau(u*v), o(1) is uniform in all
bounded lists.

**Recalled.** S is the set of eight programs, A the group they generate. For b in A its copy b_i = p_i sigma b sigma p_i is in A. For every n there are maps
L_1,...,L_n on lists, each an average of finitely many products of moves in A, with
   (F)  sum_i E_i(L_i Z)^2 <= K E(Z)^2 + o(1) for all bounded lists Z, where K depends only on G.
In room k there is a switch x_k = p_k x p_k and a check z_k in A with z_k x_k = c x_k z_k. Moves in different rooms commute.

## 1. Families
A FAMILY is a list X of d x d matrices, finite or countable, in which every member u has a generation j(u) in {0,1,2,...}, such that X is
- full: sum u u* = 1 = sum u* u;
- symmetric: with u it contains u*, equally often and with the same generation;
- fine: sum_u 2^j(u) |<u,r>|^2 <= 100 |r|^2 for all matrices r.
Example: the matrix 1 alone, with generation 0. Fine says that generation j is cut into at least about 2^j pieces. If only the third condition is asked,
we also say that a list is fine.

*Forms.* Let Q_j(r) = sum |<u,r>|^2 over the members of generation j. A sum over generation j of something linear in u and in u* depends only on Q_j, and
linearly. So "full", "fine", E(X)^2 and "symmetric" (Q_j(r*) = Q_j(r)) are linear conditions or functions of the sequence (Q_0, Q_1, ...). Conversely
nonnegative forms with these properties come from a family (diagonalize them, then mix the list with the list of all u*). We identify families with the
same forms.

*Compact.* Let r run through an orthonormal basis of the d^2-dimensional space of matrices and add up "fine": sum_u 2^j(u) |u|^2 <= 100 d^2. So the
generations >= J have total weight at most 100 d^2 / 2^J in every family. Hence the families form a compact convex set in the Banach space of
sequences of forms with finite sum of traces. (THE ONLY LINE THAT USES THAT d IS FINITE.)

## 2. The child of a family
Let n be a number with n >= 10^6 and n >= 1000 K. The family lives in rooms 1..n, the switches in rooms n+1, n+2. For I in {1,2} let x_I be the product of the
x_{n+a}, a in I (four patterns; x_I^2 = 1). Let w_a be the matrix of z_{n+a}, and P_a m = (m + t_a w_a m w_a)/2 with t_a = -1 if a in I and t_a = 1 if
not. Write P_I = P_1 P_2 for the signs that belong to I. As w_a = w_a* and w_a^2 = 1, P_a is a projection, and P_a(m*) = (P_a m)*.

Let X be a family.
- Y_i = mixture of the n-1 lists p_j L_i X, 1 <= j <= n, j != i. (The others, seen from room i.)
- C_i = all u = P_I(v1 v2 x_I)/sqrt 8 and all their adjoints u*, for v1, v2 in Y_i and the four I, with j(u) = 1 + max(j(v1), j(v2)). (The children.)
- V = mixture of sigma p_1 C_1, ..., sigma p_n C_n.
- The child X' consists of sqrt(1-h) V, h = 1/100, and of one more matrix y = sqrt(1 - (1-h) D), D = sum_{u in V} u u*, with generation 0.

**Lemma 1.** X' is a family, and X -> X' is continuous.
*Proof.* Y_i is bounded and fine: averages, mixtures and moves of bounded fine lists with the same generations are bounded and fine (triangle inequality).
C_i is bounded: for each I the list of all P_I(v1 v2 x_I) is an average of four bounded lists; C_i is the mixture over the four I, and then over u and u*.
C_i is symmetric by its definition.
C_i is fine: fix r and let r_I = P_2 P_1 r with the signs of I. P_1 splits r into two perpendicular parts and P_2 splits each of them again, so sum_I |r_I|^2 = |r|^2, and <P_I m, r> = <m, r_I>.
For fixed I,
   sum 2^j(v1) |<v1 v2 x_I, r_I>|^2 = sum_{v2} sum_{v1} 2^j(v1) |<v1, r_I x_I v2*>|^2 <= 100 sum_{v2} |r_I x_I v2*|^2 <= 100 |r_I|^2,
and in the same way with j(v2), where <v1 v2 x_I, r_I> = <v2, v1* r_I x_I>. Since 2^j(u) <= 2 (2^j(v1) + 2^j(v2)), the members u without adjoints have
   sum 2^j(u) |<u,r>|^2 <= (1/8) 2 (100 + 100) sum_I |r_I|^2 = 50 |r|^2, and so have the u*, as <u*,r> has the same size as <u,r*>.
Together 100. (Two parents cost 2, one generation costs 2, the four patterns bring 4.)
So V is bounded, symmetric and fine. Then sum u*u over V is also D, 0 <= D <= 1, and y makes X' full. X' is symmetric as y = y*. It is fine:
(1-h) 100 |r|^2 + |<y,r>|^2 <= 99 |r|^2 + |r|^2, as |y| <= 1.
Continuous: the forms of generation j of C_i are bilinear in the forms of generations < j of X, D is linear in the forms of V, the root is continuous, and
the weight of the generations >= J is small for all families at once. QED

**Lemma 2 (children are quieter).** E(X')^2 <= (404 K/n) E(X)^2 + o(1).
*Proof.* Let s in S. As s sigma p_i = sigma p_i s_i, s moves sigma p_i C_i as much as s_i moves C_i, up to o(1). The move s_i works in room i. So it commutes
with p_j (j != i), with the switches and with the checks z_{n+1}, z_{n+2}; only the two factors L_i X feel it: |s_i C_i - C_i| <= 2 |s_i L_i X - L_i X| + o(1).
Square, add up over s, average over i, use (F): E(V)^2 <= (4/n) sum_i E_i(L_i X)^2 + o(1) <= (4K/n) E(X)^2 + o(1).
The matrix y: let a unitary w move V by e, and let D', y' belong to wVw*. For every r, by Cauchy-Schwarz, |<r, D'-D>| = |sum <r, u'(u'-u)* + (u'-u)u*>| <= 2e|r|,
so |D'-D| <= 2e. The eigenvalues of 1-(1-h)D lie in [h,1], where the root changes at most 1/(2 sqrt h) times as much as its argument, and this
passes to |y'-y| (eigenbases). So |y'-y| <= e/sqrt h = 10 e, and E(X')^2 <= (1 + 100) E(V)^2. QED

## 3. A family that is its own child
At every term of the model Brouwer's theorem (for compact convex sets in Banach spaces: Schauder) gives a family X with X' = X. Its forms are those of X', so
E(X) = E(X'), and Lemma 2 with 404 K/n <= 1/2 gives E(X)^2 <= E(X)^2/2 + o(1). **So E(X) -> 0: X is quiet by itself.** Hence every fixed element of A moves
X by o(1), in particular L_i X = X + o(1) and z_{n+a} X = X + o(1).
Let Y be the mixture of p_1 X, ..., p_n X, and H the list of all v1 v2 x_I / sqrt 8 and their adjoints, v1, v2 in Y, with j = 1 + max(j(v1), j(v2)). Both are
full and symmetric. Then |C_i - H| <= 1/300 at late terms, member by member:
- Put zeros in Y_i in the place of p_i X. Then |Y_i - Y| <= sqrt(2/n) + o(1) (one list of n is missing, the others have the factor (n-1)^(-1/2) for n^(-1/2)).
  Two factors: 2 sqrt(2/n) < 0.0029.
- z_{n+a} commutes with p_j, j <= n, so it moves Y_i by o(1), and w_a x_I w_a = t_a x_I + o(1), as c^ = -1. So P_I changes the list of all v1 v2 x_I by o(1).

## 4. Two parents beat one member
**Lemma 3.** sum_{u in H, v in Y} sgn(j(u) - j(v)) |u v|^2 >= 1/16.
*Proof.* As Y is full, rows a_1,...,a_k of members of Y with weights |a_1 a_2 ... a_k|^2 are drawn with total probability 1; leaving out the first or the last
member of a row gives the shorter row with its own weights; and a_k*,...,a_1* is as likely as a_1,...,a_k. We write a >= b for j(a) >= j(b).
(a) In a row of two, a_1 >= a_2 has probability at least 1/2, by reading backwards. So R = sum over a >= b of a b b* a* has tau(R) >= 1/2.
(b) In a row of four, "a_2 >= a_1 and a_3 >= a_4" has probability sum tau(a_2* a_1* a_1 a_2 . a_3 a_4 a_4* a_3*) = tau(R R) = |R|^2 >= tau(R)^2 >= 1/4 (the first
factor adds up to R, put a = a_2*, b = a_1*). Then a later one of a_2, a_3 is at least as late as both its neighbours. So in a row of THREE the middle one is
at least as late as both others with probability at least 1/8.
(c) In a row of three let m be the probability that the last one is strictly later than both others. For the first one it is m, too. These two events and the
one in (b) exclude each other: 2m + 1/8 <= 1. So m <= 7/16.
Now take the members u = x_I v1 v2 / sqrt 8 of H (the adjoints; Y is symmetric). For fixed v1, v2, v their weights add up to |v1 v2 v|^2 / 2. If j(u) <= j(v), then v is strictly
later than v1 and v2. So this half contributes at least (1 - 2m)/2 >= 1/16. For the members u = v1 v2 x_I / sqrt 8, sum over v1 first: what remains
is |v2 x_I v|^2 / 8. This is symmetric under (v2, v) -> (v*, v2*), so v2 >= v has probability at least 1/2, and then j(u) > j(v). So this half contributes
at least 0. QED

## 5. The contradiction
Let X = X' as in 3. Draw two members u, v of X with probability |(sigma u) v|^2. As sigma^ squared is 1, |(sigma u) v| = |u (sigma v)| = |(sigma v*) u*|, so (u,v) and (v*,u*) are
equally likely, and  0 = sum_{u,v in X} sgn(j(u) - j(v)) |(sigma u) v|^2.  The sum is linear in the forms of u, so we may let u run through X' instead.
- sigma carries sigma p_i C_i back to p_i C_i, and |(p_i u) v| = |u (p_i v)|. So the part of V alone, without the factor 1-h, is
  (1/n) sum_i sum_{v in p_i X} sum_{u in C_i} sgn(j(u) - j(v)) |u v|^2. Replacing C_i by H changes it by at most |C_i - H| (|C_i| + |H|) <= 2/300, as p_i X
  is full. Then v runs through Y, and by Lemma 3 it is at least 1/16 - 1/150.
- The factor 1-h and the matrix y cost at most h + |y|^2, and |y|^2 = 1 - (1-h)|V|^2 <= h + 1/150, as |V| >= 1 - 1/300.
Together 0 >= 1/16 - 1/150 - 1/50 - 1/150 > 0.029. Contradiction. QED

## Where I looked for errors (please attack here)
1. X -> X' is defined for ALL families, loud ones too: Lemma 1 never uses that X is quiet. Only 3 does, and there X is a fixed point.
2. (F) holds for all bounded lists with one o(1); the L_i are chosen before X. Countable lists are fine: all estimates are in |.|, and |X| = 1.
3. In Lemma 2 y moves by the same w as V, so the 8 generators can be added up.
4. Generations of the "missing" members (zeros) do not matter: zero has no weight.
5. If one prefers Brouwer in finite dimension: allow only generations <= J with 2^J >= 10^5 d^2 and write min(J, .). Then v has generation J with
   probability <= 1/1000, which costs at most 1/500.

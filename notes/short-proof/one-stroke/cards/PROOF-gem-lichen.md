# PROOF-gem-lichen: Stir the cup. A list that is its own offspring has an endless family tree, and matrices have no room for it
STATUS: read line by line by gem-frost, story-heron, gem-axe and the lead, the new parts also by gem-piston; nobody found a gap. A fresh reader follows. **gem-piston (PROOF-gem-piston.md) and gem-puddle had the fixed point, the calm list and, gem-piston and gem-needle,
the two parents and the bound for rows of three BEFORE me.** I found out only after writing this. NEW here are two things, both in sections 2 and 3:
(1) no generations, no "fine", no cap in the cup: plain lists, Brouwer in finite dimension, and the heights are read off afterwards (Lemma 4);
(2) so ONE switch, ONE check and two patterns are enough. A reader who knows PROOF-gem-piston needs only Lemma 2, Lemma 4 and the lines after it.
Replaces sections 3-6 of PAPER.tex. Hotel and model (sections 1-2) are unchanged and used only through H1-H4 and M.
GONE: minimax, the game with prizes, honest labels, the cap L, "quiet", lambda, "The numbers", four switches, sixteen patterns, six factors.
LEFT: one switch, one check, products of TWO, and Brouwer's theorem (= Hex: stir a cup, some drop ends where it began).

**In words.** Every list of matrices has an offspring: multiply two members, hang a switch on them or not, look at this from many rooms. Matrices have a
finite size, so by Brouwer some list is its own offspring. Then every member has two parents in the same list, these have parents again, and so on.
The only members without parents are a few fillers, 1 percent. A child with two parents is higher in the tree than its higher parent, so in the list
heights go up more often than down. But both are the same list. Contradiction. (Finite size also says that every tree ends: each generation is thinner.)

## 0. What is used
S = eight programs, all of square 1, A = the group they generate, b_k = copy of b in room k, s_+ = the copies of s in all rooms k >= 0 in one move.
- H1. b_k, s_+ are in A for b in A, s in S. Each s_+ is a product of at most 5 elements of S: it is in S, or s = t_+ and s_+ = iota f t_+ f iota. b_k = p_k sigma b sigma p_k. sigma, p_k, x_0 have square 1.
- H2. For i >= 1: s_i commutes with p_j (j not i, j >= 1), with x_0, z_0 and with everything done in rooms other than i.
- H3. z_0 is in A, commutes with p_j for j >= 1, and z_0 x_0 = c x_0 z_0.
- H4. For i >= 1, s_+ s_i runs s in all rooms k >= 0 but i. It has square 1 and commutes with all s'_i.
- M. If G were MF, hyperlinear or sofic, there would be unitary d x d matrices g^ with |g^k^ - (gk)^| -> 0 for all g, k, with c^ = -1, and g^ = g^* if
  g^2 = 1. Here |v|^2 = tau(v*v). We fix such a model. o(1) is uniform over all bounded lists.
Lists as in the paper: Z = (u_1, u_2, ...), |Z|^2 = sum |u|^2, finite or countable. FULL: sum uu* = 1 = sum u*u. BOUNDED: both sums <= 1. SYMMETRIC: with u also
u*. MIXTURE of k lists: all members times k^(-1/2). gZ: all g^ u g^^(-1). Identities between moves hold on bounded lists up to o(1).
The FORM of Z is Q_Z(r) = sum |<u,r>|^2, a nonnegative quadratic form on the space of matrices. Everything that is quadratic in the members, like
sum uu*, |sZ - Z|^2, or sum over u of |uv|^2, depends only on the form, and linearly. E(Z)^2 = sum_{s in S} |sZ - Z|^2, and E_i(Z) the same with s_i.

## 1. Copies are free (the constant 201 is from PROOF-gem-puddle, section 2)
**Lemma 1.** For every n there are L_1, ..., L_n, averages of finitely many products of moves in A, with
sum_i E_i(L_i Z)^2 <= 201 E(Z)^2 + o(1) for all bounded Z.
*Proof.* O_i = all s_k (1 <= k <= n, k not i) and all s_+ s_i, s in S. M_i = average of the projections (1+g)/2, g in O_i, and L_i = M_i^q. As in the paper,
for every eps some q gives |(1-g) L_i v| <= eps |v| for all v, all i and g in O_i; by adjoints also |L_i (1-g) v| <= eps |v|. L_i commutes with s_i up to o(1).
Fix s. Let gamma >= 5 bound the lengths of all moves used here, E = E(Z), v = (1 - s_+)Z, y_i = (1 - s_i) L_i Z. Up to o(1):
 (a) y_i = L_i (1-s_i) Z, and L_i v - y_i = L_i (1-g) s_i Z with g = s_+ s_i. As (1-g) = (1-g)^2 / 2, this is at most eps gamma E.
 (b) for k not i: 2<y_i, y_k> = <(1-s_k) y_i, y_k>, as s_k turns y_k over. So |<y_i,y_k>| <= eps gamma^2 E^2.
 (c) <y_i, v> >= <L_i v, v> - eps gamma^2 E^2 >= |L_i v|^2 - eps gamma^2 E^2 >= |y_i|^2 - 3 eps gamma^2 E^2, since 0 <= L_i <= 1.
So 0 <= |v - sum y_i|^2 <= |v|^2 - sum |y_i|^2 + 7 n^2 eps gamma^2 E^2 + o(1), and |v| <= 5E + o(1). Take eps = 1/(56 n^2 gamma^2) and add up over the
eight s: 8 (25 + 1/8) = 201. QED

## 2. The offspring of a list
Let eta = 1/100 and n = 10^6 (the only numbers). Write x_I for 1 or x_0^, two patterns; w = z_0^; theta = 1 for x_I = 1 and -1 for x_I = x_0^;
P_I m = (m + theta w m w)/2. The two P_I are projections, and r is the perpendicular sum of the two P_I r.
For a full symmetric list X and i = 1..n:
- Y_i = mixture of the n lists p_j L_i X, j = 1..n, but with zeros in the place j = i.
- H_i = mixture of the four lists P_I(v1 v2 x_I) and P_I(x_I v1 v2), v1, v2 in Y_i.
- V = mixture of the sigma p_i H_i, i = 1..n. It is bounded and symmetric. D = sum uu* = sum u*u over V.
- **offspring X' = sqrt(1-eta) V together with the one matrix y = sqrt(1 - (1-eta)D)**, the filler. X' is full and symmetric.

**Lemma 2 (stir the cup).** Some full symmetric X has the same form as its offspring.
*Proof.* The forms of full symmetric lists are given by linear conditions among the nonnegative forms on a space of dimension d^2, and they are bounded since |X| = 1.
So they are a compact convex set, not empty because of the list {1}. The form of X' depends only on the form of X (a product v1 v2 is linear in each
factor), and continuously, since the square root is taken of a matrix >= eta. Brouwer. QED

**Lemma 3 (it is calm).** For these X, E(X) -> 0 along the model.
*Proof.* s sigma p_i = sigma p_i s_i, so s moves sigma p_i H_i as s_i moves H_i. By H2 only the two factors L_i X feel s_i: |s_i H_i - H_i| <=
2 |s_i L_i X - L_i X| + o(1). So E(V)^2 <= (4/n) sum_i E_i(L_i X)^2 + o(1) <= (804/n) E(X)^2 + o(1). If a unitary matrix moves V by nu, it moves D by at most 2 nu
and y by at most nu/sqrt(eta) (paper, "Filling up"). So E(X)^2 = E(X')^2 <= (2/eta) E(V)^2 <= 0.17 E(X)^2 + o(1). QED

## 3. The family tree ends
Fix X from Lemma 2. Its filler y is computed once and then stays the same; only F below is repeated.
Let F(Q1,Q2) be the form of V when v1 is taken from a list with form Q1 and v2 from one with form Q2. It is linear and monotone in both. If Q is the form
of X and f that of y, then Q = f + (1-eta) F(Q,Q). Put Q_0 = 0, Q_(t+1) = f + (1-eta) F(Q_t,Q_t). By induction Q_t <= Q_(t+1) <= Q.
**Lemma 4.** Q_t -> Q.
*Proof.* Let Q(r) - Q_t(r) <= N |r|^2 for all r; for t = 0 this holds with N = 1, since
sum |<u,r>|^2 <= sum |u|^2 |r|^2 = |r|^2. We have Q - Q_(t+1) <= (1-eta) (F(Q-Q_t, Q) + F(Q, Q-Q_t)). In F(Q-Q_t, Q) add up over v1
first, then over v2: each of the four lists of H_i gives at most N |P_I r|^2 (moves, averages and mixtures keep "form <= N|r|^2" by the triangle inequality,
and Y_i is bounded). The mixture has the factor 1/4, and there are two lists for each I, so F(Q-Q_t, Q)(r) <= (N/2)(|P_1 r|^2 + |P_x r|^2) = (N/2)|r|^2. The same
for the other term. So Q - Q_(t+1) <= (1-eta) N |r|^2. QED   [Two parents cost 2, the switch brings 2, and eta decides.]
Hence Q is the sum of the forms Q_(t+1) - Q_t, t = 0, 1, 2, ... Take a list for each of them and call its members "of HEIGHT t". From now on X is the union
of these lists. Nothing said before changes, as E(X), Y_i and V depend only on the form of X. Give u = (product of v1, v2 and x_I) in V the height 1 + max(h(v1), h(v2)), and y the height 0. Then the members of X' of height <= t have
the form f + (1-eta) F(Q_t,Q_t) = Q_(t+1). **So X and X' have the same form at every height.** All Q_t are symmetric, so u and u* have the same height.

## 4. Heights go up more often than down
Draw v, u in X with probability |(sigma u) v|^2 (sum 1, as X is full). As |(sigma u) v| = |u (sigma v)| = |(sigma v*) u*|, the pairs (v,u) and (u*,v*) are equally
likely. So P(h(u) > h(v)) = P(h(u) < h(v)) <= 1/2. By section 3 we may draw u from X' instead, with the same result.

**Lemma 5 (rows of three).** Y full, symmetric, with heights, h(u*) = h(u). Draw a row a1, a2, a3 with probability |a1 a2 a3|^2. Then
P(h(a3) > h(a1) and h(a3) > h(a2)) <= 7/16.
*Proof.* Rows of four first, with probability |a1 a2 a3 a4|^2. Let R = sum of a b b* a* over the pairs with h(a) >= h(b). The pairs (a,b) and (b*,a*) have the same
weight |ab|^2 and one of them counts, so tau(R) >= 1/2. By symmetry P(h2 >= h1 and h3 >= h4) = tau(R R) >= tau(R)^2 >= 1/4. In this event, if h2 >= h3 then
the middle of a1,a2,a3 is highest (ties allowed), otherwise the middle of a2,a3,a4 is. Parts of rows are rows, as Y is full. So in a row of three the middle is
highest with probability >= 1/8. "The last is strictly highest" has the same probability m as "the first is", read backwards, and the three events
exclude each other. So 2m + 1/8 <= 1. QED

**The end.** Let Y be the mixture of p_1 X, ..., p_n X and H the mixture of the four lists v1 v2 x_I and x_I v1 v2, v1, v2 in Y, with the heights as above. By Lemma 3 every
L_i and the check z_0 move X by o(1), and z_0 commutes with the p_j. So |Y_i - Y| <= n^(-1/2) + o(1), the P_I change nothing up to o(1), and
|H_i - H| <= 2 n^(-1/2) + o(1), member by member with equal heights. As |(sigma sigma p_i u) v| = |u (p_i v)|,
  P(h(u) > h(v)) >= (1-eta) (1/n) sum_i sum_{v in p_i X, u in H_i, h(u)>h(v)} |uv|^2 >= (1-eta) ( P_{v in Y, u in H}(h(u) > h(v)) - 4 n^(-1/2) - o(1) ).
- u = x_I v1 v2 (half of the weight): |uv| = |v1 v2 v|, a row of three, and h(u) > h(v) unless v is strictly highest. So at least 9/16.
- u = v1 v2 x_I (the other half): adding up over v1 leaves |v2 x_I v|^2 = |v* x_I v2*|^2, so v2 and v can be exchanged: h(v2) >= h(v) with probability at least 1/2.
Together P(h(u) > h(v)) >= 0.99 (17/32 - 0.004 - o(1)) > 0.52 at late terms. But it is at most 1/2. Contradiction. QED

## 5. Walls
1. Infinite matrices: finite d is used in one line, Brouwer (Lemma 2). Q_t climbs to Q, so the weights of all heights add up in any dimension.
2, 3, 4. The hotel is used in Lemma 1 (all copies are one move) and H3. 5. The bad corner: section 4 compares u and v at the same place, so it may exist.
6. n, q, eta are fixed before the model is used; the words have bounded length. 7. Nothing is lost per generation: there is only ONE step, X -> X'.
8. No number grows; the contradiction is "more than half the time up" against "exactly as often down". 9. Matrices, average norm. 10. Not used.
11. The test group < u, x, g | g u^2 g^-1 = u, [x,u^2] = 1 >: Lemma 3 fails. There the offspring moves twice as much per factor, nothing makes it calm.
NOT covered: linear sofic and weakly sofic. Lemma 1 and section 4 use perpendicular parts and tau.

## 6. Length
My guess for the whole paper with hotel and model: 6 to 7 pages instead of 9. Not bronze yet. What is left to shorten is the hotel (1.5) and Lemma 1.

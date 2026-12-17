# PROOF-gem-puddle: the second half with one number, one fixed point and no game
**OVERTAKEN. Read PROOF-gem-lichen-2.md**: the same fixed point with one switch and no labels, from the hotel to the end.
In between there was a joint text, gem-puddle/second.tex (gem-piston's two parents and two switches, plus sections 1 and 2 below). It is correct according to
gem-flint (ANSWER-PROOF-gem-puddle-second-flint.md, with some wording to add), but withdrawn because lichen-2 is simpler. Below: the version with six factors.
Replaces everything in PAPER.tex after the section "From the group to matrices". STATUS: the fixed point part was read by the lead against the paper;
the new lemma in section 2 has been checked only by its author. The exact form of that lemma is from gem-spring-1; "best of six", H_i and V+ are the paper's.

**In words.** The hotel takes a list of matrices and gives back a list that is cut more finely. It does so continuously, so some list comes back
unchanged. This list is cut more finely than itself. That is impossible.

## 0. What we use
*Hotel.* Eight programs S with s^2 = 1; A = all their products. For s in S and k >= 0: s_k runs s in room k alone, s_+ runs s in all rooms k >= 0 at once.
Both are in A, and s_+ is a product of at most 5 elements of S: it is in S itself, or s = t_+ with t in S and s_+ = iota f t_+ f iota.
sigma, p_k, x_k have square 1. s_k = p_k sigma s sigma p_k. Moves in different rooms commute. x_j x_k = x_k x_j. The check z_k is in A, and
z_k x_k = c x_k z_k.
*Model.* Unitary d x d matrices g^ with |g^k^ - (gk)^| -> 0, c^ = -1, and g^ self-adjoint if g^2 = 1. Here <u,v> = tau(u* v) and |v|^2 = <v,v>.
o(1) tends to 0 along the model, WITH ONE BOUND FOR ALL BOUNDED LISTS. "Late" = from some term on.
*Lists.* A list X = (u_1,...,u_m) is one long vector. Full: |rX| = |r| = |Xr| for all matrices r. Bounded: <= instead of =. Products and mixtures of
full (bounded) lists are full (bounded). A move acts by gX = (g^ u g^*). Relations of G may be used on bounded lists up to o(1).
E(X)^2 = sum_{s in S} |sX - X|^2, and E_i(X)^2 = the same with s_i in place of s. We take **n = 10^7 rooms**, i = 0,...,n-1. This is the only number.

## 1. Averages that forget the other rooms
For i < n let O_i be the finite set of all s_k (k < n, k != i) and all s_+ s_i, s in S. These moves are in A, have square 1 and do nothing in room i, so
they commute with every s_i. Let N = |O_i|, let M_i be the average of the projections (1+g)/2, g in O_i, and Lambda_i = M_i^q. For g in O_i and all v
    |(1-g) Lambda_i v|^2 = 4 <Lambda_i v, (1-g)/2 Lambda_i v> <= 4N <Lambda_i v, (1-M_i) Lambda_i v> <= 4N |v|^2 / (2q+1),
since (2q+1) t^(2q) (1-t) <= (1-t)(1 + t + ... + t^(2q)) <= 1 for 0 <= t <= 1. So, given e > 0, we fix q, before any list is chosen, with
    (1)   |(1-g) Lambda_i v| <= e|v|   for all i < n, g in O_i and ALL v.

## 2. Copies are free
**Lemma.** For a suitable q, all bounded lists X satisfy  sum_{i<n} E_i(Lambda_i X)^2 <= 201 E(X)^2 + o(1).
*Proof.* Let b(g) = gX - X. Then b(gh) = b(g) + g b(h) + o(1), and |b(g)| <= C E(X) + o(1) if g is a product of C elements of S. Let C serve for all s_i
and all g in O_i, and put B = C E(X). Fix s in S and let y_i = Lambda_i b(s_i), so |y_i| <= B + o(1). If g^2 = 1, then g b(g) = -b(g) + o(1).
 (a) *y_i hardly sees b(g) for g in O_i:* 2<y_i, b(g)> = <y_i, (1-g) b(g)> + o(1) = <(1-g) y_i, b(g)> + o(1), at most e B^2 + o(1) by (1).
 (b) *Two rooms:* s_k commutes with Lambda_k, so s_k y_k = -y_k + o(1). For i != k, by (1), 2|<y_i,y_k>| = |<(1-s_k) y_i, y_k>| + o(1) <= e B^2 + o(1).
 (c) *All rooms at once:* let g = s_+ s_i. Then s_+ = g s_i, so b(s_+) = b(g) + g b(s_i) + o(1). By (a) and (1), <y_i, b(s_+)> differs from <y_i, b(s_i)>
     by at most 2e B^2 + o(1). And <y_i, b(s_i)> = <Lambda_i b(s_i), b(s_i)> >= |y_i|^2, since the eigenvalues t of Lambda_i satisfy t >= t^2.
 Pythagoras: 0 <= |b(s_+) - sum y_i|^2 <= |b(s_+)|^2 - sum |y_i|^2 + (4n + n^2) e B^2 + o(1). Here |b(s_+)|^2 <= 25 E(X)^2 + o(1).
 Choose e with 8(4n + n^2) e C^2 <= 1. As s_i Lambda_i X - Lambda_i X = y_i + o(1), adding up over the eight s gives 201 E(X)^2 + o(1). QED

## 3. The cup: honest labels
Fix a term of the model and J with 2^J >= 1000 d^2. Each member u of a list has a label j(u) in {-7,...,J}. The labels are *honest* if
sum_u 2^j(u) |<u,r>|^2 <= |r|^2 for all matrices r: a high label promises a fine cut. Moves, mixtures and averages of lists with equal labels stay honest.
*Symmetric*: with u also u*, equally often, with the same label. Let **Q = all full, symmetric, honest lists**, where we only look at the forms
Q_j(r) = sum over label j of |<u,r>|^2. These forms determine sum over label j of B(u,u) for every expression B that is linear in u and in u*. So "full",
"symmetric", "honest" are linear conditions, and Q is compact and convex, in a space of finite dimension. It contains the matrix 1 with label 0.

## 4. The spoon: X -> V+
Let X be in Q. The switches hang in the rooms n,...,n+3. For I in {1,2,3,4} let x_I be the product of the switches in I, w_a the matrix of the a-th check.
- Y_i = mixture of the n-1 lists p_j Lambda_i X, j < n, j != i. It is bounded, symmetric, honest and leaves out room i.
- P_a m = (m + t_a w_a m w_a)/2, with t_a = -1 if a is in I and 1 if not. H_i = all u = P_1P_2P_3P_4( 1/4 v_1v_2v_3 x_I v_4v_5v_6 ), v's in Y_i, all 16 sets I,
  with label j(u) = min(J, 1 + max j(v_a)): **one higher than the best of six**. H_i is bounded and symmetric.
- *H_i is honest.* Let r_I = P_4P_3P_2P_1 r. Then sum_I |r_I|^2 = |r|^2. For each I and each place a, sum over v's of 2^j(v_a) |<v_1v_2v_3 x_I v_4v_5v_6, r_I>|^2
  <= |r_I|^2 (first add up over v_a, honest, then over the others, bounded). Since 2^j(u) <= 2 sum_a 2^j(v_a), the total is <= (2*6/16)|r|^2 <= |r|^2.
- V = mixture of all sigma p_i H_i, i < n. Bounded, symmetric, honest. D = sum over V of u u* = sum of u* u, with eigenvalues in [0,1].
- V+ = sqrt(1-h) V together with y = sqrt(1 - (1-h)D), label -7, where h = 2^-7. It is full, symmetric, and honest as (1-h)|r|^2 + h|<y,r>|^2 <= |r|^2.
So V+ is in Q, for every X in Q. Its forms are continuous in those of X: Lambda_i is linear, products are polynomial, and 1-(1-h)D >= h.
**By Brouwer's theorem there is X in Q such that V+ has the same forms as X.** We fix it, at every term of the model.

## 5. The unchanged list is quiet
s sigma p_i = sigma p_i s_i, and s_i commutes with checks, switches and p_j (j != i). So s moves sigma p_i H_i by at most 6|s_i Lambda_i X - Lambda_i X| + o(1), and
    E(V)^2 <= (36/n) sum_i E_i(Lambda_i X)^2 + o(1) <= (36*201/n) E(X)^2 + o(1).
If a unitary w moves V by a, it moves D by at most 2a (Cauchy-Schwarz, V bounded), so it moves y by at most a/sqrt(h), as the square root has slope at most
1/(2 sqrt h) on [h,1]. Hence E(V+)^2 <= (1 + 2^7) E(V)^2. The energy depends only on the forms, so E(X) = E(V+), and
    E(X)^2 <= (129*36*201/10^7) E(X)^2 + o(1) <= (1/2) E(X)^2 + o(1).     **So E(X) = o(1).** All Lambda_i and all four checks move X by o(1).

## 6. The unchanged list is finer than itself
Draw u, v from X with probability |(sigma u) v|^2. Let Phi(X,Z) = sum over v in X, u in Z of sgn(j(u) - j(v)) |(sigma u) v|^2; it depends only on the forms.
As |(sigma v) u| = |v (sigma u)| = |(sigma u*) v*| and X is symmetric, **Phi(X,X) = 0**. We show Phi(X,V+) > 0. As V+ and X have the same forms, that is the end.

**Best of six.** Let Y be the mixture of p_0 X,...,p_(n-1) X. It is full, symmetric, honest. Let H be the mixture of the 16 lists YYY x_I YYY, labels as in H_i. Then
    (2)   sum over v in Y, u in H of sgn(j(u) - j(v)) |uv|^2 >= 1/4 - 1/500.
*Proof.* As Y is full, we may draw a row a_1a_2a_3a_4 from Y with probability |a_1a_2a_3a_4|^2 and take v = a_4, while j(u) >= min(J, 1 + max(j(a_1),j(a_2),j(a_3))).
Honesty, added up over an orthonormal basis, gives label J a weight of at most d^2/2^J <= 1/1000. So u wins unless this happens or a_4 has a higher label than
a_1, a_2, a_3. Call the probability of the latter m. Reading the row backwards with stars, a_1 is higher than the other three also with probability m. Both
exclude the event F: j(a_2) >= j(a_1) and j(a_3) >= j(a_4). So 2m + P(F) <= 1. Let R = sum of a b b* a* over pairs with j(a) >= j(b). The pairs a,b and b*,a* have
the same weight |ab|^2 and one of them counts, so tau(R) >= 1/2. Then P(F) = tau(R R) = |R|^2 >= tau(R)^2 >= 1/4. So m <= 3/8, u wins with probability at least
5/8 - 1/1000, and (2) follows. QED

**H_i is near H.** Compare member by member, with zeros in Y_i in the place of p_i X. By section 5, |Y_i - Y| <= sqrt(2/n) + o(1). So the lists before the projections
differ by at most 6 sqrt(2/n) + o(1) < 1/200 at late terms. The checks move Y_i by o(1), and w_a x_I w_a = t_a x_I + o(1), so each P_a changes the list by o(1).
Hence |H_i - H| <= 1/100 at late terms.

**The end.** sigma sigma = 1 = p_i p_i as matrices, so |(sigma sigma p_i u) v| = |(p_i u) v| = |u (p_i v)|, and
    Phi(X,V) = (1/n) sum_i sum_{v in p_i X, u in H_i} sgn(j(u)-j(v)) |uv|^2 >= (left side of (2)) - 2/100 >= 1/4 - 1/500 - 1/50 > 1/5.
Going from V to V+ costs at most h + |y|^2 < 1/25, since |y|^2 = 1 - (1-h)|V|^2 and |V| >= 1 - 1/100. So 0 = Phi(X,X) = Phi(X,V+) > 1/5 - 1/25 > 0.
This is impossible, so G has no model. **End of proof.**

## Where finite size is used
Twice, both in sections 3 and 4: Q lies in a space of finite dimension (Brouwer), and the labels stop at J. The one theorem cited is Brouwer's.

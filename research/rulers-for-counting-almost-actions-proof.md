---
rg: 2
id: rulers-for-counting-almost-actions-proof
kind: route
title: Property (T) makes labelled expanders rigid, sparse products leave true actions only small pieces, and random F_m-sets times cycles overflow the finer scale
target: rulers-for-counting-almost-actions
requires: [total-action-counts-can-hide-instability, equal-action-counts-do-not-give-stability, almost-action-density-bounds-permutation-stability, alternating-products-more-almost-actions-than-true, action-densities-of-well-known-groups]
---

Notation as on the claim page. log d! = d log d + O(d).

## 0. The test

Let G be flexibly stable and k = eps/20. By the uniform form of stability (`almost-action-density-bounds-permutation-stability`) there are R, a, d_0 such that for d >= d_0 every s in V(R,a,d) has a true action r on D points, d <= D <= (1+k)d, that agrees with s on {1,...,d} outside k d points for each generator. Let s, s' have such r, r' with the same D and r' = psi r psi^-1 for some psi in Sym(D). At most k d points of {1,...,d} are mapped by psi outside {1,...,d}. So there is phi in Sym(d) that agrees with psi outside k d points. For all but at most 6kd points y of {1,...,d} the equations s'(y) = r'(y), y = phi(x) = psi(x), r(x) = s(x) and psi(s(x)) = phi(s(x)) hold, and then s'(y) = phi s phi^-1(y). So dist(s,s') <= 6k < eps. Hence a set of almost actions with pairwise distance > eps has at most sum c(D) elements. QED

## 1. Theorem 1

Suppose that for some eps there are no such R, a, B. Cover: for an invariant random subgroup theta of G say that a neighbourhood of theta (given by finitely many words and a > 0) is good if any two almost actions of G on the same number d of points, with defect at most a for finitely many given relations and local statistics in the neighbourhood, have dist <= eps, for d >= d_0. If some theta had no good neighbourhood, there would be s_i, s'_i on d_i -> infinity points, with defects tending to 0 and statistics tending to theta, and dist(s_i,s'_i) > eps. But G is amenable, so both sequences are hyperfinite (Schramm) and have the same limit, and then dist(s_i,s'_i) -> 0. For finite graphs this is the theorem of Newman and Sohler (see also Elek); for actions, that is for graphs with directed and labelled edges, and for limits that need not be free, it is Proposition 6.8 of Becker, Lubotzky and Thom, https://arxiv.org/abs/1801.08381. They state it for one sequence of almost actions and one of true actions; the proof uses only that one of the two sequences is hyperfinite. So every theta has a good neighbourhood. Finitely many of them cover the compact space of invariant random subgroups of G, and for R large and a small all almost actions on many points have statistics in their union. So T_eps <= number of these neighbourhoods for d large; for the finitely many small d the number of types is finite anyway. Contradiction. QED

## 2. Theorem 2

Let k >= 1 and let Y be an action of F_m on q points. Then Y x Z/k is an action of G = F_m x Z on d = qk points. A word (g, z^i) fixes (y,j) if and only if gy = y and k divides i. So if Y is nearly free for the finitely many g that occur, and k is larger than the exponents i that occur, the action is in Hom_mu(S,a,d).

*Many expanders.* There is kappa > 0 such that for q -> infinity the proportion of the tuples in Sym(q)^m, m >= 2, that satisfy

(1) for every subset W of Y with |W| <= q/2 the number of pairs (y,i) with y in W, x_i y not in W is at least kappa |W|,

and that are nearly free for given words, tends to 1 (Broder and Shamir; Friedman; Nica). Let E_q be the set of these tuples; |E_q| >= (q!)^m/2 for large q.

*Types survive.* Let Y, Y' be in E_q and let phi: Y x Z/k -> Y' x Z/k be a bijection with phi(x_i p) = x_i phi(p) for all i and all but eps d points p for each i. For some j the restriction of phi to Y x {j} has at most m eps q exceptions, all i together. Cut Y into the sets W_l = {y : phi(y,j) in Y' x {l}}. An arrow of Y that leaves some W_l is an exception. If all W_l had at most q/2 elements, (1) would give at least kappa q exceptions; for m eps < kappa/2 this is impossible. So one W_l has more than q/2 elements, and (1) for its complement gives |Y - W_l| <= (m eps/kappa) q; here arrows into the complement are counted by arrows out of it, which are equally many. So phi gives an injective map from W_l to Y' that respects all but m eps q arrows. Extend it to a bijection. Then dist(Y,Y') <= C_1 eps with C_1 depending on m and kappa only.

*Counting.* For a fixed Y' the number of Y in Sym(q)^m with dist(Y,Y') <= C_1 eps is at most q! * 2^{mq} q^{C_1 eps m q}. So E_q contains at least (q!)^{m-1} 2^{-mq-1} q^{-C_1 eps m q} elements of pairwise distance > C_1 eps, and the corresponding actions Y x Z/k have pairwise distance > eps. With q = d/k,

    log T_eps(Hom_mu(S,a,d)) >= (m - 1 - C_1 eps m)(d/k) log(d/k) - O(d).

Take eps with C_1 eps m < 1/2. The right side is larger than d log C for every C, for d large, whatever k was. True actions are almost actions, so T_eps(V_mu) is at least as large. QED

## 3. The rings and groups for Theorem 3

**3.1. The subshift.** Let W be the substitution 0 -> 01, 1 -> 00 and w_n = W^n(0). W^n(0) and W^n(1) have length 2^n and differ exactly in the last letter (induction). W is primitive; let X be the set of two-sided sequences all of whose finite subwords occur in some w_n. X is a minimal infinite subshift. The word 00 occurs in X, so w_n w_n occurs in X. Hence all subwords of length at most 2^n of the periodic sequence ...w_n w_n w_n... occur in X; and every word that occurs in X occurs in w_n for all large n. The least period of ...w_n w_n... is 2^n: it divides 2^n, and w_n = W^{n-1}(0) W^{n-1}(1) is not a square.

**3.2. The rings.** Let R be the ring of finite sums of f_i t^i, i in Z, with f_i: X -> F_2 locally constant and t f t^-1 = f shifted by one. Let u be the function x -> x_0. R is generated by u, t, t^-1.

*R is simple.* Let I be an ideal, not 0. After multiplication by a power of t it contains b = sum f_i t^i with f_0 not 0. X is infinite and minimal, so no point is periodic. Choose a nonempty open closed set O on which f_0 = 1 and which is disjoint from its shifts by all i that are not 0 and occur in b. Then 1_O b 1_O = 1_O is in I. By minimality finitely many shifts of O cover X, so 1 is in I.

*R_n is the full matrix ring,* since the shifts of w_n separate the 2^n coordinates (the least period is 2^n), so u and its conjugates by powers of t generate all diagonal matrices.

*Limit.* Let p be a noncommutative polynomial in u, t, t^-1. Write p as sum f_i t^i, where f_i is a polynomial in finitely many shifts of u. For large n the powers t^i that occur are independent over the diagonal matrices. So p = 0 in R_n if and only if all f_i vanish on all windows of ...w_n w_n..., and by 3.1 this holds for all large n if and only if p = 0 in R. If p is not 0 in R, then p is not 0 in R_n for all large n.

**3.3. The groups.** Let Q_n = EL_3(R_n) = SL_{3*2^n}(F_2), and L = EL_3(R), with the generators e_ij(r), r in {1,u,t,t^-1}. Q_n is a simple group, and different n give groups that are not isomorphic. By 3.2 a word in the generators is trivial in L if and only if it is trivial in Q_n for all large n; if it is not trivial in L, it is not trivial in Q_n for all large n.

*Uniform property (T).* All Q_n, with these generators, are quotients of EL_3 of the free ring on three letters, which has property (T) (Ershov and Jaikin-Zapirain). So there is K > 0 such that for all n and every unitary representation of Q_n, a unit vector that is moved by at most h by each generator is within K h of an invariant vector.

*L has no finite quotients except 1.* Let N be a normal subgroup of finite index. For each i, j the set of r with e_ij(r) in N is an additive subgroup of finite index in R. From [e_12(r), e_23(s)] = e_13(rs) and the other relations of this kind the intersection I of these six subgroups satisfies: if r is in I, then all e_ij(rs) and e_ij(sr) are in N, so rs and sr are in I. So I is an ideal of finite index in R. R is infinite and simple, so I = R and N = L.

**3.4. The product.** Let J = {n_1 < n_2 < ...}, P in the product of the Q_n, n in J, as on the claim page, and S the direct sum of these Q_n. *S lies in P and P/S = L.* P maps onto finite products of the Q_n, which are simple and pairwise not isomorphic. Fix n in J. R_n is finite and R has no finite quotients except 0. So some polynomial p is 0 in R and not 0 in R_n. By 3.2 p = 0 in R_{n'} for all large n'. Then e_12(p) in P has only finitely many coordinates that are not 1, and the one at n is not 1. As in 2.3 of `equal-action-counts-do-not-give-stability-proof`, P contains Q_n. By 3.3 an element of P is trivial in L if and only if it lies in S.

For i >= 1 let E_i be the product of the Q_n with n in {n_1,...,n_i}. As there, P = E_i x P_i, where P_i consists of the elements that are trivial in these coordinates, and P_i maps onto L with kernel S n P_i.

**3.5. Choice of J.** Choose n_1 < q_1 < n_2 < q_2 < ... such that, with v_i the order of Z/2 wr E_i,

(i) |Q_{q_i}| >= 2^{2^{2 v_i}},   (ii) |Q_{n_{i+1}}| > (4|Q_{q_i}|)!.

## 4. Few true actions: the second half of (b)

Let d_i = 2|Q_{q_i}| and let G = Z/2 wr P act on D points, d_i <= D <= 2 d_i. By (ii) the simple groups Q_n, n in J, n >= n_{i+1}, are too large to act nontrivially. So S n P_i acts trivially, P_i acts through L, and L has no finite quotients. So P_i acts trivially, and P acts through E_i. For h in P_i the lamp at gh and the lamp at g act in the same way, because the lamp at g is the conjugate of the lamp at 1 by g. So G acts through Z/2 wr E_i, a group of order v_i. It has at most 2^{v_i} subgroups, so at most 2^{v_i} transitive actions up to isomorphism, and

    c(D) <= (D+1)^{2^{v_i}}.

By (i) 2^{v_i} log(2d_i + 1) = o(d_i). So c(D) = e^{o(d_i)}.

## 5. Many almost actions: the first half of (b)

For a finite P-set or Q_n-set X and f: X -> Z/2 let X_f be the set X x Z/2 on which the generators of P act on the first coordinate and the lamp c at 1 acts by c(x,a) = (x, a + f(x)). The lamp at g acts by (x,a) -> (x, a + f(g^-1 x)). So all lamps commute and have order at most 2.

**5.1. The limit mu.** A word in the generators of G gives a pair (A, g), where g is a word in the generators of P and A a finite list of elements g_1,...,g_l of P, given by words, repetitions allowed, with (x,a) -> (gx, a + sum f(g_j^-1 gx)). Let mu = 0 if g is not 1 in L. If g = 1 in L, let mu = 1 if every element of L occurs an even number of times among the images of g_1,...,g_l, and mu = 1/2 otherwise.

*For X = Q_n with left multiplication, n large, and most f: X -> Z/2, X_f is near mu* for given finitely many words and given tolerance. If g is not 1 in L, it has no fixed points on Q_n. If g = 1 in L, it is 1 in Q_n for large n, and elements g_j with equal images in L have equal images in Q_n, those with different images different ones. So the sum is a sum of f over a fixed number of different points g_j^-1 x, or empty. For random f the proportion of x for which it is 0 has mean 1/2 and variance O(1/|X|).

*Relations hold exactly.* If a word is trivial in G, then g = 1 in P and every element of P occurs an even number of times among the g_j. The same is then true in L, and so in Q_n for large n. So the word acts trivially on X_f for X = Q_n, every f and all large n, also for n outside J.

**5.2. Rigidity.** Let X = Q_n, |X| = N, d = 2N. Let f, f' be functions with at least N/3 values 1 each, and let phi be a bijection of X x Z/2 such that phi intertwines the generators of X_f and X_{f'} outside eps d points for each generator. As in 5.1 of `equal-action-counts-do-not-give-stability-proof`, applied to the group Q_n with its uniform constant and to the graph of phi in (X x Z/2)^2, there are invariant subsets Y_1, Y_2 of X x Z/2 and an equivariant bijection psi: Y_1 -> Y_2, with |Y_1| >= d - C_3 eps d and psi = phi outside C_3 eps d points; C_3 does not depend on n. X x Z/2 consists of two free orbits of size d/2. For C_3 eps < 1/2 this gives Y_1 = Y_2 = X x Z/2. So psi(x,a) = (x r_a, pi(a)) with r_0, r_1 in Q_n and pi a permutation of Z/2. There are 2N^2 such maps.

psi c psi^-1 agrees with the lamp c' of X_{f'} outside C_2 eps d points. If r_0 is not r_1, then for every x with f(x) = 1 the map psi c psi^-1 sends (x r_0, pi(0)) to (x r_1, pi(1)) and changes the first coordinate, which c' never does. This gives at least N/3 = d/6 disagreements, impossible for C_2 eps < 1/6. So r_0 = r_1 = r. Then psi c psi^-1 adds f(y r^-1) at the point (y, .), and f'(y) = f(y r^-1) for all but C_2 eps N points y (each such y counts for two points).

**5.3. Counting.** For given f the number of f' with dist(X_f, X_{f'}) <= eps is at most N 2^{H(C_2 eps) N}, where H is the binary entropy function, C_2 eps < 1/2. By 5.1 at least 2^{N-1} functions f have at least N/3 values 1 and give an element of V_mu(R,S,a,d), n large. So

    T_eps(V_mu(R,S,a,d)) >= 2^{N - 1 - H(C_2 eps) N}/N.

With n = q_i and d_i = 2N this is at least C^{d_i} for i large and any C < 2^{(1 - H(C_2 eps))/2}. This proves (b). By the Test, with the restriction to almost actions near mu, G is not flexibly stable near mu.

## 6. The scale d! is silent: (a)

**6.1. Many true actions near mu, for all d.** Given S and a, take a fixed large n in J and a function f on X = Q_n such that X_f is within a/2 of mu for the words in S (5.1). P maps onto Q_n, so X_f is a true action of G. For any d take the disjoint union of [d/(2N)] copies of X_f, N = |Q_n|, and fewer than 2N fixed points. For large d it is in Hom_mu(S,a,d). The P-orbits have N points, so there are at most d/N + 2N orbits, and the centraliser has order at most d^{d/N + 2N}. So Hom_mu(S,a,d) has at least d!/d^{d/N + 2N} elements. This is at least (d!)^{1-h} with h = 2/N, for large d. For stronger S and a one can take n larger. So t_mu(G) >= 0.

**6.2. b_mu(G) <= 0.** Let k >= 4 and let U be a subgroup of the ring generated by u, t, t^-1 inside the product of the R_n, n in J, that contains 1, u, t, t^-1, has 2^k elements, and maps injectively to R. Fix a basis of U that contains these four elements. (1, u, t, t^-1 are independent over F_2 in R, and R is infinite.) Let U_ij = e_ij(U), an elementary abelian group of order 2^k. By 5.1 mu = 0 on its elements that are not 1. Let an almost action of G near mu on d points be given, with defect a and tolerance a; write a' for quantities that depend on a and k and tend to 0 with a.

*A finite group* H with l given generators: almost actions of H with small defect are close to true actions, so their number is at most e^{O(d)} d^{(1 + a')d} (at most d! e^{O(d)} true actions of a finite group: choose a spanning forest; the constants depend on H).

*Near-free tuples.* A basis of U_ij acts such that all but a' d points lie in orbits with at least 2^k points. So it has at most (2^-k + a')d orbits. If a permutation v commutes with all elements of the basis outside a' d points, then v is determined by the removed arrows and by one value on each remaining component, as in part 3 of `total-action-counts-can-hide-instability-proof`. So there are at most e^{O(d)} d^{(2^-k + a')d} such v.

*Chain.* The first basis, that of U_12, has at most e^{O(d)} d^{(1+a')d} choices. In the order 12, 13, 23, 21, 31, 32 each of the groups U_ij commutes with the one before it, since the products of the corresponding matrix units vanish. So each of the 5k further basis elements has at most e^{O(d)} d^{(2^-k + a')d} choices. All generators of P are now chosen.

*The lamp.* Let H = Z/2 wr U_12, a finite group, generated by c and the basis of U_12. The number of pairs (basis of U_12, c) that occur is at most e^{O(d)} d^{(1+a')d}. This set of pairs is invariant under renaming. The centraliser of the basis has at most d^{(2^-k + a')d} elements, so each basis has at least d!/d^{(2^-k + a')d} renamings. So for each basis there are at most e^{O(d)} d^{(2^-k + 2a')d} choices of c.

Together the number of almost actions near mu is at most e^{O(d)} d^{d(1 + (5k+1) 2^-k + (5k+3) a')}. Choose first k large, then a small. So b_mu(G) <= 0. With t_mu <= b_mu and 6.1, both are 0. This proves (a). G is residually finite, because P is and the lamp group is Z/2 (Gruenberg). QED

## 7. The entries of the tables, and the easy part of Theorem 3

**Existence.** An infinite amenable group without finite quotients has almost actions that are nearly free (Folner sets), and its only true finite actions are trivial.

**Alternating products.** Let G, A, B, A_m, B_m, S_m = Alt(k_m) be as in `alternating-products-more-almost-actions-than-true-proof`, and let mu be 1 on the words that are trivial in A * B and 0 on the others. By (2.2) there, the action of S_m on itself is near mu for large m. So true actions near mu exist, and copies of one of them with some fixed points, as in 6.1, give t_mu >= 0. G has e^{O(d)} types of true actions, so t_mu <= 0. For b_mu take a free action of A_m and, independently and at random, a free action of B_m on d points, d a multiple of |A_m||B_m|. All given relations of G hold for large m. A word w that is trivial in A * B is trivial in A_m * B_m for large m and fixes every point. Otherwise w is a reduced product of l >= 1 factors in A_m * B_m. If l = 1, w has no fixed points. If l >= 2, follow a point y through the factors. Rename the points of the action of B_m by a uniform random permutation. Whenever the path enters an orbit of B_m that it has not met before, the other points of this orbit are uniform among the points that lie in no orbit of B_m met so far, at least d - O(1) points. Outside an event of probability O(1/d) none of them is y or lies in an orbit of A_m met so far (that of y included), and no two of them, nor one of them and the point of entry, share an orbit of A_m. Then every orbit that the path enters is new, and the path does not end at y. So the expected number of fixed points of w is O(1), where the constants depend on m and l. By Markov's inequality at least half of the pairs of actions are near mu, for d large. With the count in part 4 there, b_mu >= 2 - 1 = 1.

**Amenable groups:** b <= 0 is in `action-densities-of-well-known-groups`; the number of types is Theorem 1.

**F_m x Z.** b_mu = t_mu = 0 and the instability near mu are in `equal-action-counts-do-not-give-stability`. The number of types is Theorem 2: for given S let k be larger than all exponents of z in S; then the last formula of section 2 gives (d!)^{c/k} for each c < 1/2, for large multiples d of k. For the upper bound in the Attempts let the precision contain z,...,z^k. Then z has at most (1/k + a')d orbits, so its centraliser up to a d points has at most e^{O(d)} d^{(1/k + a')d} elements, and up to isomorphism there are at most e^{O(d)} d^{(m+1)(1/k + a')d} almost actions near mu.

**F_m.** For k = 1 section 2 gives at least (d!)^{m-1-C eps} types up to eps. The number of isomorphism classes is the sum of |C(pi)|^{m-1} over the conjugacy classes of Sym(d) (Burnside's lemma), so at most e^{O(d^{1/2})} (d!)^{m-1}.

**P and G are not flexibly stable.** Let s be the action of Q_{q_i} on itself, N points. It satisfies any given relations of P for large i. Suppose a true action r of P on D points, N <= D <= (1+k)N, agrees with s outside k N points for each generator. As in section 4, r acts through E_i. So its orbits have at most |E_i| = o(N) points, and some union W of orbits of r has between D/3 and 2D/3 points. Few arrows of s leave the part of W in {1,...,N}: at most 24 k N. By uniform property (T) the Cayley graphs of the Q_n are expanders with one constant. For small k this is a contradiction. For G and X_f, X = Q_{q_i}, use the same argument for the restriction to P, with a union W of between D/5 and 3D/10 points: X x Z/2 consists of two expanders with N points each, and W is not close to a union of them. QED

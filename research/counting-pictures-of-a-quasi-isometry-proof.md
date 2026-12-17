---
rg: 2
id: counting-pictures-of-a-quasi-isometry-proof
kind: route
title: "Pictures as states, an invariant measure from slow growth, and rigidity theorems for the lower bounds"
target: counting-pictures-of-a-quasi-isometry
requires: []
---

The proofs use published theorems, named where they are used and credited on the page of the claim. Some of them we know only from quotations; see the list at the end.

Notation as in `counting-pictures-of-a-quasi-isometry`. G and H are infinite. E = G x H, B_n = B_n^G x B_n^H, pictures P_n(r) = r^-1 R cut to B_n. C, c are
positive constants that may change and never depend on n. Balls are symmetric: B_n^-1 = B_n.

**0. Steps.** Let D = 2L^2 + 2L + 1. *Any two points of R are joined by a chain in R in which neighbours r, r' satisfy
r^-1 r' in B_D.* Take a path in G between the G-coordinates, and for every point of it a point of R whose G-coordinate is
within L (at the ends the given points). Neighbours have G-distance at most 2L+1, so H-distance at most L(2L+1) + L. []

## Theorem 0

The *behaviour* of r in R for n steps is the set of all finite sequences (u_1,...,u_m), m <= n, u_i in B_D, with r u_1, r u_1 u_2, ..., r u_1...u_m in R. A machine that makes no mistake for n steps from r and from r', starting in the same state, shows
that r and r' have the same behaviour for n steps. So N_R(n) is at least the number of behaviours for n steps.
*First inequality.* By 0, a point r x of R with x in B_n is reached from r by a chain in R with steps in B_D, of at most n + 2 steps: the path in G has at most n steps. So the behaviour for n + 2 steps determines the picture of radius n.
*Second inequality.* Take as states the pairs (j,P), 0 <= j <= n, P a picture of radius Dj. Start at r in (n, P_(Dn)(r)). In the state (j,P), j >= 1, the step u is allowed iff u is in P, and then the next state is (j-1, u^-1 P cut to B_(D(j-1))). This is the picture of radius D(j-1) at the new place. There are at most
(n+1) p_R(Dn) states.
*Bounded.* If p_R is bounded, the set {r^-1 R} is finite (proof of Theorem 1). Take it as the set of states; so N_R is bounded. The converse is the first inequality. []
*Expansion growth.* Let s(n,j) be the largest number of points of the closure X of {r^-1 R} that can be told apart by pictures of radius j after at most n common steps S -> u^-1 S, u in B_D. Then p_R(n) <= s(n+2,D) and s(n,j) <= p_R(Dn+j). For the first:
if w is in S and not in S', |w| <= n, go from 1 to w in S by a chain as above; at the first step that S' does not allow, the pictures of radius D differ. For the second: equal pictures of radius Dn+j allow the same chains of n steps, and equal pictures of radius j
remain. So p_R is the expansion growth of this pseudogroup in the sense of Egashira, up to n -> Cn+C. []

## Theorem 1

p is nondecreasing, p(0) = 1. Let p(n) <= n/D and k = floor(n/D). As p(n) is an integer, p(kD) <= p(n) <= k, so k >= 1. The k+1
numbers p(0), p(D), ..., p(kD) lie in {1,...,k} and do not decrease, so p(jD) = p((j+1)D) for some j < k. So P_(jD)(r)
determines P_((j+1)D)(r). *Let P_(jD)(r) = P_(jD)(s), r, s in R. Then r^-1 R = s^-1 R.* For u in B_D: ru is in R iff u is in
P_((j+1)D)(r) = P_((j+1)D)(s) iff su is in R. In this case P_(jD)(ru) = u^-1(r^-1 R cut to u B_(jD)), and u B_(jD) lies in
B_((j+1)D); so P_(jD)(ru) = P_(jD)(su). By 0 and induction along chains, r^-1 R and s^-1 R contain the same points. []

So the set {r^-1 R : r in R} is finite. Let K = {e in E : eR = R}. r^-1 R = s^-1 R iff s r^-1 is in K, so R is a union of
finitely many cosets K r_i. The projection of R to G is L-dense, so finitely many right cosets of the projection K_G cover G,
and K_G has finite index; the same for K_H. If (g,1) is in K, take a fixed (x,y) in R: (gx,y) is in R, so d(x,gx) <= L by (b), and
g is in the finite set x B_L x^-1. So K -> K_G has finite kernel, and K -> K_H too. So G and H are virtually isomorphic.

Conversely let G_0/M = H_0/N with finite M, N and finite index. K = {(g,h) in G_0 x H_0 : gM corresponds to hN} is a comparison,
because G_0 -> G and G_0 -> G_0/M are quasi-isometries, and r^-1 K = K for r in K. []

## Theorem 2

T = {(g,k) : there are (g,h) in R and (h',k) in S with d(h,h') <= 2 L_1}, L_1 the larger constant. T is not empty and it is a
comparison: (a) for g take (g_1,h) in R near g and (h',k) in S near h; (b) follows by the triangle inequality. For t = (g,k) in T choose
such h, h', and put b = h^-1 h', |b| <= 2 L_1. For |x|, |y| <= n: (gx,ky) is in T iff there are z, w with (gx,hz) in R, (h'w,ky) in S and
|z^-1 b w| <= 2 L_1. Here |z| <= L_1 n + L_1 and |w| <= L_1 n + L_1. So P_n(t) is determined by b and the pictures of R at (g,h) and of S at
(h',k) of radius (L_1+1)n + L_1. []

(Reflexive: the diagonal. Symmetric: exchange the coordinates.)

## Theorem 3

(The first half, the measure, is the theorem of Ghys, Langevin and Walczak for this pseudogroup; we give the proof, as we need only a liminf.)

Let X be the closure of {r^-1 R : r in R} in the compact space of subsets of E. Every S in X contains 1, is a comparison with the
same L, and s^-1 S is in X for s in S. S -> S cut to B_n maps X onto the set Q_n of the p(n) pictures.

*A measure.* Suppose liminf (1/n) log p(n) = 0. *For every m and every a > 0 there is an n >= m with p(n+m) <= (1+a) p(n)*;
otherwise p(n) would grow exponentially, with a positive liminf. So there is a sequence n_1 < n_2 < ... with p(n_m + m) <= (1 + 1/m) p(n_m).
Let nu_m be the uniform measure on Q_(n_m), or on a subset of X that contains exactly one S for each picture, and let mu be a weak limit
of these measures on X.

*mu is invariant under partial translations:* for u in E and every clopen set Z in {S in X : u^-1 in S},
mu{S : u in S, u^-1 S in Z} = mu(Z). Fix u and let Z be given by pictures of radius j. Let m >= |u| + j, n = n_m, and write
q' = Q_(n+m), q = Q_n, so |q| <= |q'| <= (1+1/m)|q|. Restriction maps q' onto q, and
sum over Q in q of (number of preimages - 1) = |q'| - |q| <= |q|/m. (1)
Let a(u) be the number of Q in q with u in Q, and a'(u) the same for q'. Restriction gives a(u) <= a'(u) <= a(u) + |q|/m. Translation
P -> u^-1 P cut to B_n maps {P in q' : u in P} into {Q in q : u^-1 in Q}, and onto: if Q is the picture at r in R and u^-1 is in Q, then
r u^-1 is in R and its picture of radius n+m is mapped to Q. So a'(u) >= a(u^-1), and also a'(u^-1) >= a(u). So
a'(u) <= a(u) + |q|/m <= a'(u^-1) + |q|/m <= a(u^-1) + 2|q|/m, and

  sum over Q in q with u^-1 in Q of (number of preimages under translation - 1) = a'(u) - a(u^-1) <= 2|q|/m.   (2)

Let z be the number of Q in q that belong to Z, and z_1 the number of Q in q with u in Q and "u^-1 Q in Z" (this is decided inside B_n as
m >= |u| + j and n >= m). By (1) the number of P in q' with u in P and u^-1 P in Z differs from z_1 by at most |q|/m; by (2) it differs from z by
at most 2|q|/m. So |z_1 - z|/|q| <= 3/m. In the limit, mu{S : u in S, u^-1 S in Z} = mu(Z). []

*The coupling.* Let W be the set of all eS, e in E, S in X. In the space of nonempty subsets of E, W is closed and locally compact: if e_i S_i -> S' and
s in S', then s is in e_i S_i for large i, so s^-1 e_i S_i is in X, and s^-1 S' is in X. X = {S in W : 1 in S} is compact and open. E acts on W.
 - G acts properly and cocompactly: if S and gS both contain points of a finite set A, (b) leaves finitely many g; and every S in W contains some (g,h) with
   |h| <= L, so g^-1 S is in the compact set {S : S meets {1} x B_L}. The same for H.
 - W is a countable union of the sets eX. Cut W into Borel pieces W_i inside e_i X and put M(Y) = sum of mu(e_i^-1 (Y cut to W_i)). As mu is invariant
   under partial translations, M is independent of the choices and E-invariant. It is finite on compact sets, and M(X) = 1.
So (W,M) is a measure coupling of G and H; multiply it by a free probability-measure preserving action of E to make the actions free. Fundamental domains
can be chosen inside compact sets, each covered by finitely many translates of the other: the cocycles are bounded. []

## Theorem 4

Let L_0 be the group that contains G and H. It is a finite product of a real linear algebraic group and of linear groups over nonarchimedean local fields k_i.
Choose V in L_0 compact and symmetric with HV = L_0 = VG: a product of a ball {|v| <= const, |v^-1| <= const} of matrices in the real factor and a finite
union of left cosets of U_i = GL_N(O_i) cut to the group in the others. R = {(g,h) : h^-1 g in V} is a comparison, as the word metrics of G and H are
quasi-isometric to a left invariant metric of L_0. For r = (g,h) in R put c(r) = h^-1 g in V. Then

  P_n(r) = {(x,y) in B_n : y^-1 c(r) x in V}.                                                    (3)

*Real factor.* For each of the |B_n| pairs (x,y), (3) is a system of a bounded number of polynomial inequalities of bounded degree in the matrix entries of c(r)
and its inverse. The number of sign patterns of M polynomials of bounded degree in N variables is at most C M^N (Warren). So at most C |B_n|^N patterns.
*Other factors.* (3) depends only on c(r) modulo the intersection of the groups x U_i x^-1, |x| <= n. The entries of x and x^-1 have absolute value at most
exp(Cn), so this intersection contains a congruence subgroup of index at most exp(Cn) in U_i.
As |B_n| <= exp(Cn), we get p(n) <= exp(Cn). In a simply connected nilpotent Lie group, |B_n| <= C n^C, and only the real case occurs. []

## Theorem 5

**5a. An isometry that moves nothing far.** Let L = Isom(X) be as in the theorem, o a base point. *If z in L moves every point of the ball B(o,n) by at most C, then
|Ad(z) - 1| <= C' exp(-c n).* Such z lie in a compact set. Let a = exp(tA), A in the open positive Weyl chamber, |A| = 1, t = n - const, and k in the maximal compact
K. Then z moves k^-1 a o by at most C, so a^-1 (k z k^-1) a lies in a compact set. In root spaces, the part of Ad(kzk^-1) that maps l_b to l_e is
multiplied by exp(t(b(A) - e(A))) under this conjugation. So all parts with b(A) > e(A) are at most C exp(-c n). Let f(z) be the maximum over k in K of the norm of
these parts. f is a semialgebraic function on a compact semialgebraic set, and f(z) = 0 iff z normalizes every minimal parabolic subgroup, that is, acts
trivially on the Furstenberg boundary; then z commutes with the identity component of L, so it moves all points of X
by the same distance, and z = 1. The inequality of Lojasiewicz gives |Ad(z) - 1| <= C f(z)^c. []

**5b. Higher rank, quaternionic, Cayley.** H is quasi-isometric to X, so it has a finite normal subgroup with quotient a uniform lattice in L
(Kleiner-Leeb, Pansu). By Theorem 2 with a one-picture comparison we may replace H by this quotient; p_R changes only to at most C p_R(Cn+C). So
let H be a uniform lattice in L. Let R be a comparison. It gives a quasi-isometry of X, which is at bounded distance from an isometry s (Kleiner-Leeb, Pansu).
Replace H by s^-1 H s: then c(r) = h^-1 g lies in a compact set V for all r = (g,h) in R. Let r, r_1 have the same picture of radius n, c = c(r), c_1 = c(r_1). For (x,y) in this
picture y^-1 c x and y^-1 c_1 x are in V, so x^-1 (c^-1 c_1) x is in V^-1 V. The x that occur are L-dense in B_n^G (up to its rim), and G is uniform. So
c^-1 c_1 moves the points of a ball of radius c'n by at most C, and by 5a it is exp(-c n)-close to 1. So p(n) is at least the least number of balls of radius C exp(-cn)
that cover c(R).

Suppose G and H are not virtually isomorphic. Let L^0 be the identity component, simple and of finite index in L, G^0 and H^0 the intersections with it. By
Ratner's theorem for the diagonal of L^0 x L^0 acting on (G^0 x H^0)\(L^0 x L^0), the closure of the orbit of the base point is the orbit of a closed connected
group between the diagonal and L^0 x L^0; the Lie algebra is simple, so this is one of the two. For the diagonal the orbit is closed with finite volume, and
the intersection of G^0 and H^0 has finite index in both; excluded. (This step is Lemma 4.6 in Furman 1999.) So H^0 G^0 is dense in L^0, and the closure of HG contains L^0.
For g in G there is (gb,h) in R with |b| <= L, so
h^-1 g is in Y = union of the sets c(R) b^-1, b in B_L^G. So HG lies in HY. Y is relatively compact and H is discrete, so the closure of HY is H times the closure of Y, and it
contains L^0. By Baire the closure of Y has interior, and so has the closure of c(R). So it takes at least C exp(c n dim L) balls to cover c(R). []

**5c. Real hyperbolic space, d >= 3.** Suppose liminf (1/n) log p(n) = 0. By Theorem 3 there is an integrable measure coupling of G and H (bounded cocycles). By
Bader-Furman-Sauer (Theorem D) H has a finite normal subgroup whose quotient is a lattice in L = Isom(H^d). It is quasi-isometric to H^d, so hyperbolic, so
uniform. By Theorem 2 with one-picture comparisons we may replace G and H by finite-index subgroups and by this quotient; the hypothesis on p survives. So let G and H be
torsion-free uniform lattices in L. Take X, mu, W, M of Theorem 3 for the new comparison. Stabilizers of G and of H in W are finite, so trivial, and W itself is
a coupling. Pass to an ergodic component of M; it is again E-invariant, and its restriction to X, normalized, is invariant under partial translations; call these M and mu again.
By the same theorem there are an embedding of H as a lattice in L, perhaps another one than before (injective, as H is torsion-free), and a measurable map Phi: W -> L with
Phi((g,h)S) = g Phi(S) h^-1, where H is now identified with its new image; and Phi_*M is either a multiple of the counting measure on a double coset, and then
G and H are commensurable up to conjugation, and we are done, or a multiple of a Haar measure of L or L^0. We show that the last case contradicts the growth of p.

Let e > 0 be small and A in X compact with mu(A) > 1 - e, Phi continuous on A. So there is a j such that S, S' in A with the same picture of radius j have Phi(S)^-1 Phi(S') in a
given small compact neighbourhood of 1. For S in X and y in H let us say that y is *bad for S* if there is a u = (x,y_1) in S with d(y,y_1) <= L and u^-1 S not in A. By
invariance of mu,

  mu{S : y bad for S} <= sum over u of mu{S : u in S, u^-1 S not in A} = integral over S' not in A of #{u = (x,y_1) : d(y,y_1) <= L, u^-1 in S'} <= C e,

because by (b) at most C points of S' have an H-coordinate in a ball of radius L (y_1^-1 is in B_L^-1-translates of y^-1: finitely many y_1, and for each at most C values x).
Let F_n = {y in H : d(yo,o) <= n}. So the mean over S of the share of bad y in F_n is at most Ce, and there is a set X_n in X of measure at least 1 - C sqrt(e) for whose elements
at most the share sqrt(e) of F_n is bad. Let S, S_1 in X_n have the same picture of radius Cn + j, with C so large that all u with y in F_n are in B_(Cn). For at least the share
1 - 2 sqrt(e) of the y in F_n, y is bad neither for S nor for S_1. Take u = (x,y_1) in S with d(y,y_1) <= L; it is also in S_1, and u^-1 S, u^-1 S_1 are in A and have the
same picture of radius j. So Phi(u^-1 S) = x^-1 Phi(S) y_1 and Phi(u^-1 S_1) = x^-1 Phi(S_1) y_1 are close, so y_1^-1 z y_1 lies in a compact set, where z = Phi(S)^-1 Phi(S_1). So z moves the
point yo by at most C, for all but the share 2 sqrt(e) of the points yo in the ball of radius n. The directions of these points are equidistributed in the sphere S^(d-1), up to
constants, and most of the points have distance >= n - C(e) from o. If e is small, there are d + 1 of them, p_0, ..., p_d, in general position (with a bound that depends only on d).
z moves each p_i by at most C; p_i has distance about n from o. So z moves each of the directions of the p_i by at most C exp(-n), in the visual metric at o, once we know that z o is at bounded
distance from o, which holds because o is near the geodesics between the p_i. The stabilizer in L of d + 1 points of the sphere in general position is trivial, the map z -> (z p_i)
is an immersion there, and z lies in a compact set; so z is C exp(-n)-close to 1. (If z is not near 1 at all, then in the limit it would fix d + 1 points in general position, so be 1.)

So all S in X_n with one picture of radius Cn + j have Phi(S) in one ball of radius C exp(-n), and such a set has measure at most C exp(-c n) as Phi_*M is Haar. So p(Cn+j) >= (1/2C) exp(cn)
for all n: a contradiction. []

## Theorem 6

If the projection of D to one factor is discrete, D is virtually a product of two free groups (Burger-Mozes), and all nonabelian free groups are commensurable. Let now
the closure M of the projection D_1 to Aut(T) be nondiscrete. Fix v in T, v' in T'. For a vertex w, M_w is compact and open; let M_(w,n) be the fixator of the ball B(w,n), and
i_w(n) the index of M_(w,n) in M_w; i = i_v.

*i(n) >= 2^(cn).* If M_(w,n) = M_(w,n+1) for all w and one n, then M_(w,n) fixes B(w,n+1), so it lies in M_(w',n) for all neighbours w', and by induction it fixes T; so M
is discrete. So for each n there is a w, in a finite set w_1, ..., w_k of representatives, with i_w(n+1) >= 2 i_w(n). So the product of the i_(w_j)(n) is at least 2^n, and one of
them is at least 2^(n/k). And i_v(n + d(v,w)) >= c i_w(n), since M_(v,n+d(v,w)) lies in M_(w,n), and M_v cut with M_w has finite index in both. []

*Pictures count at least i.* F acts freely on its Cayley tree T_F. R gives a quasi-isometry T x T' -> T_F x T_F'. By Kapovich-Kleiner-Leeb it is at bounded distance from a product
of quasi-isometries, a: T -> T_F and a' (exchange F and F' if necessary). So for r = (l,(f,f')) in R the point f is within C of a(l v). Let (x,(y,y')) be in the picture of radius n at r. Then
fy is within C of a(l x v). So the picture determines the map u -> f^-1 a(l u), up to an error C, for all u in B(v,cn), because every such u is within C of a point xv with x in
B_n, and (up to L) x occurs in the picture. (D is uniform: choose x with x(v,v') near (u,v').)
For l_0 in D with l_0 v = v choose r in R with D-coordinate l = l_0 b, |b| <= L. Then f is within C of a(l_0 b v), so within C' of a(v), and f lies in a fixed finite set. If l_0 and l_1 have the
same picture, the same b and the same f, then a(l_0 b u) and a(l_1 b u) are C-close for u in B(v,cn). So l_0 and l_1 are C-close on B(v,cn - C). Both fix v. So for each u in this ball the geodesics
from v to l_0 u and l_1 u have the same length and C-close ends, so they agree except for the last C steps. As every vertex is on a geodesic from v that is C longer, l_0 = l_1 on
B(v,cn - 2C). So D_1 cut to M_v meets at most C p(n) cosets of M_(v,cn-2C). It is dense in M_v, so it meets all. So p(n) >= c i(cn - C). []

*Arithmetic case.* PGL_2(Q_p) contains a uniform free lattice, and so does PGL_2(Q_q). Apply Theorem 4 to D and the product of these, and Theorem 2.
*U(Alt(d)).* The stabilizer of v in U(Alt(d)) acts on B(v,n) through a group of order |Alt(d)| times |Alt(d-1)| to the power (number of vertices at distance 1, ..., n-1 from v). So i(n) >= exp(c (d-1)^n).

## Theorem 7

Write A = Z/4, B = (Z/2)^2, Q = Z^d; elements are (c,p), c: Q -> A with finite support, p in Q.

*Upper bound.* Let s: A -> B be a bijection with s(0) = 0. R = {((c,p),(s c,p))} is the graph of an isometry for the generators "move in Q" and "change the lamp here". The picture of radius n at
(c,p) depends only on c on the ball of radius n around p: the lamps changed by a word of length n lie there. So p(n) <= 4^((2n+1)^d).

*Lower bound, d >= 2.* Let R be a comparison. It gives a quasi-isometry A wr Q -> B wr Q. By Genevois and Tessera it is at bounded distance from a map q(c,p) = (a(c),b(p)), where b: Q -> Q is a
quasi-isometry. If c, c' differ only at z, then a(c), a(c') differ only within C of b(z): the points (c,z), (c',z) have distance 1. And a(c) != a(c'): for p far from z the points (c,p) and (c',p) are far apart, so
their images differ. For c, z and x in A let T_z^c(x) = a(c + x at z) - a(c), a function that lives within C of b(z).

(i) *T_z^c(x) depends only on c near z.* Let c' differ from c only at w, with C-balls around b(w) and b(z) disjoint. Near b(z), a(c') = a(c), and a(c' + x at z) = a(c + x at z), because each pair differs only at w.
(ii) *For every c and z there is an x with T_z^(c + x at z) != T_z^c.* Otherwise T_z^c(x + x') = T_z^c(x) + T_z^c(x'), so T_z^c is an injective homomorphism of Z/4 into a group of exponent 2.
(iii) *The picture sees T.* Let r = (g,h) in R with g = (c,p) and let z be at distance <= n and > C_1 from p. The element (c + x at z, p) is g times a word of length <= 2n+1; near it is the G-coordinate of a point r_1 in R, with
r^-1 r_1 in B_(Cn). The lamps of the H-coordinates of r and r_1 agree with a(c) and a(c + x at z) outside a ball of radius C around b(p). So from the picture of radius Cn at r one reads off T_z^c(x),
translated by the position of h, which is within C of b(p). To choose r_1: the picture shows all points whose G-coordinate relative to g is within L of ("x at z", then back).

(The position of h and the place where the cursor stands are known up to finitely many possibilities; this costs a finite factor.)
Take a set Z in the ball of radius n around p with at least c n^d elements, pairwise far apart and far from p. Fix all lamps outside Z. By (i) T_z depends, for z in Z, only on the lamp at z; by (ii) it takes at least two values.
So the family (T_z), z in Z, takes at least 2^|Z| values. For each choice of lamps in Z there is a point of R whose G-coordinate is within L of (c,p); it changes lamps only near p. So p_R(Cn) >= c 2^(c n^d). []

*Lower bound, d = 1.* Write a point (c,p) as a pair of vertices (c_-,c_+) of two trees at height p, c_- the lamps at places <= p and c_+ those at places > p. By Eskin, Fisher
and Whyte (part I: height-respecting maps are close to standard ones; part II: all quasi-isometries respect the height, up to orientation) a quasi-isometry is at bounded distance from
a map (c_-,c_+) -> (f(c_-),g(c_+)), up to an exchange of the trees, where f and g come from bilipschitz maps of the two boundaries and b(p) = p + const up to a bounded
error. So f respects branching: if c and c' agree at the places < z and differ at z, z < p, then f(c_-) and f(c'_-) agree at the places < b(z) - C and differ at some place in the block
I_z = [b(z) - C, b(z) + C]; and f(c_-) at the places <= b(z) + C depends only on c at the places <= z + C'.
Let T_z^c(x) be the change of the image lamps in I_z when x is added to the lamp of c at z. If T_z^c did not depend on the lamp of c at z, it would be, as in (ii), a homomorphism of Z/4 into a group of
exponent 2, and it is injective because f respects branching; impossible. Let z_1 < ... < z_k be places in [p - n, p - C''] with distances > 2C + C', k >= cn, and fix all other lamps. T_(z_i) depends only on the lamps at
z_1, ..., z_i, and for fixed lamps at z_1, ..., z_(i-1) it takes at least two values. So the family (T_(z_1), ..., T_(z_k)) takes at least 2^k values. By (iii) the picture sees it. So p_R(Cn) >= c 2^(cn). []

## Theorem 8

Z = <z> is the group of the common circle, F_i the group of the i-th surface, a free group with first l2-Betti number x_i, F_i contains Z; Z', F'_j, y_j for G_y. The groups are torsion-free. *Lines* are the cosets
gZ, *pieces* the cosets gF_i. The line gZ lies in the k pieces gF_1, ..., gF_k and in no others; the lines in F_i are the gZ with g in F_i. As k >= 3, quasi-isometries map lines and pieces
to within bounded distance of lines and pieces, and preserve incidence (Malone; for k >= 3 the lines are the two-ended vertex groups and the pieces the surface groups of Bowditch's
canonical splitting). So every S in W of Theorem 3 gives a bijection S_* of lines and pieces, with ((g,h)S)_* = h S_* g^-1, and S -> S_* is Borel.

Let W_0 = {S : S_* Z = Z'}, W_ij = {S : S_* F_i = F'_j}, and V_ij the intersection of both. W is the union of the hW_0, h in G_y, so M(W_0) > 0. All actions are free. W is the disjoint union of the gW_0 over the lines gZ, so M(W_0/Z) = M(W/G_x), and in the same way M(W_0/Z') = M(W/G_y); both are finite
and positive. Put
a_ij = M(V_ij / Z), b_ij = M(V_ij / Z'). For S in W_ij the line S_* Z lies in F'_j, so it is hZ' for exactly one coset hZ' in F'_j. So W_ij is the disjoint union of the hV_ij, hZ' in F'_j/Z', and
M(W_ij / F'_j) = b_ij. In the same way M(W_ij / F_i) = a_ij. If this is not 0, W_ij is a measure coupling of F_i and F'_j, and by Gaboriau

  x_i / a_ij = y_j / b_ij.

For S in W_0 the map S_* permutes the k pieces at the line. So the rows and the columns of (a_ij) all have the sum a = M(W_0/Z), those of (b_ij) the sum b = M(W_0/Z'). Let m_ij = a_ij/a, a doubly stochastic matrix, and
t_j = (a/b) y_j. Then b_ij/b = m_ij t_j / x_i, and the two sums give

  x_i = sum_j m_ij t_j,    1/t_j = sum_i m_ij / x_i.

As 1/t is strictly convex, 1/x_i <= sum_j m_ij / t_j. Sum over i: sum 1/x_i <= sum_j 1/t_j = sum_(i,j) m_ij / x_i = sum_i 1/x_i. So there is equality everywhere, and t_j = x_i whenever m_ij > 0. By Birkhoff there is a
permutation s with m_(i,s(i)) > 0 for all i. So x_i = (a/b) y_(s(i)). []

*Proportional vectors give commensurable groups* (Stark; Dani-Stark-Thomas). Let q x_i = p y_i after a change of order, p and q positive integers. The i-th surface of G_x has a connected cover of degree 2q with two boundary circles, each of degree q over
the boundary: for orientable surfaces of positive genus such covers exist if the number of circles has the parity of degree times Euler characteristic (W. Neumann, arXiv:math/9901085, Lemma 3.2), and 2 and 2q x_i are even. In the same way the i-th surface of G_y has a
connected cover of degree 2p with two boundary circles of degree p. Both covers are orientable, of genus q x_i = p y_i, with two boundary circles, so they are homeomorphic. Orient the common circle and lift this to the boundary circles of the covers: in each cover both circles get the
same sign with respect to an orientation of the surface, because the cover comes from an orientable surface with one boundary circle. So there is a homeomorphism that respects these orientations. Glue the k covers for G_x along two circles, each of degree q over the common circle, and those for G_y in the same way:
the two spaces are finite covers of the spaces of G_x and G_y, and they are homotopy equivalent. []

## Theorem 9

Let c be a bounded 2-cocycle of G with values in Z and E_c the set G x Z with (g,m)(x,l) = (gx, m + l + c(g,x)). R = {((g,m),(g,m))} in E_c x (G x Z) is a comparison, as c is bounded. ((x,l),(x',l')) is in the picture at ((g,m),(g,m)) iff x = x' and l' = l + c(g,x).
So the picture of radius n is determined by the function x -> c(g,x) on the ball of radius Cn in G. For an integer k, not 0, (g,m) -> (g,km) embeds E_c in E_(kc) as a subgroup of index |k|. So by Theorem 2 we may replace the class of E by a nonzero multiple.
*Surface.* G acts on the circle at infinity. Let o be the orientation cocycle (values 0, 1, -1) and e a point of the circle; c(g,x) = o(e,ge,gxe) = o(g^-1 e, e, xe) represents a nonzero multiple of the Euler class. For x in a ball B it depends only on the place of g^-1 e with respect to the
at most |B| + 1 points e, xe on the circle. So there are at most C|B| functions, and p(n) <= exp(Cn).
*Symplectic.* Let t be the Maslov cocycle of three Lagrangian subspaces and l one of them; c(g,x) = t(g^-1 l, l, xl) represents a nonzero multiple of the class of the universal cover. (On the universal cover t is the coboundary of an integer function that changes by 4 under the generator of the centre, so E embeds in E_c with index 4.) It is the signature of a quadratic form whose
matrix is linear in a frame of g^-1 l, and the signature can be read off from the signs of the coefficients of the characteristic polynomial. So for each x it is given by the signs of boundedly many polynomials of bounded degree. As in Theorem 4 (Warren) there are at most
C|B|^N functions on B, and p(n) <= exp(Cn).
*Not fewer.* By Theorem 3 a comparison with liminf (1/n) log p(n) = 0 would give a uniform measure equivalence of E and G x Z. For surface groups there is none (Das-Tessera). For m >= 2 the group E is a lattice in the universal cover of Sp(2m,R), uniform or not, so it has property (T), and G x Z has not; but property (T) is
invariant under measure equivalence (Furman). []

## Theorem 10

G = BS(m,n) = <a,t | t a^m t^-1 = a^n>, H = BS(m',n') with generators b, t'. T_G, T_H are the Bass-Serre trees; the points of G over a vertex u form a *line*, a coset of <a>. An edge at u is a *down* edge if a generator x of the stabilizer of u satisfies: x^n generates the stabilizer of the edge
(then it is the m-th power of a generator at the other end), an *up* edge if this holds with x^m (then x^m is an n-th power there). As m, n are coprime:

(1) *x^s fixes every down path of length k from u if n^k divides s. If x^s fixes u and a vertex whose height is d below u, then n^d divides s.* For the second: at a vertex of height h relative to u on the path, x^s is the power s (n/m)^h of a generator of the stabilizer. The path contains a down edge from height -(d-1) to -d, so n divides s (m/n)^(d-1), and n^d divides s m^(d-1).
The same with up, m and n exchanged.

Let R be a comparison. Lines go to lines up to bounded distance (Mosher-Sageev-Whyte, Whyte), which gives a quasi-isometry A: T_G -> T_H, and the maps between lines are quasi-isometries with one constant K. "A point of R over u" means: its G-coordinate is within L of the line over u.
Let u' have height -d relative to u and A(u') height -d' relative to A(u). Take two points on the line over u at distance t. Passing to the line over u' multiplies t by (m/n)^d, passing from the line over A(u) to that over A(u') by (m'/n')^d', up to an error that does not depend on t. Let t go to infinity: the quotient of these factors lies
between K^-2 and K^2. So with e = log(n/m)/log(n'/m') > 0

(2) *if u' is d below u, then A(u') is ed below A(u), up to an additive constant that depends only on R.*

Suppose that for every c_1 > 0 there are arbitrarily large N with p(N) <= exp(c_1 N). Fix such c_1 and N; c_1 will be small. Let u be the vertex with stabilizer <a>.
*A local symmetry.* For i = 0, 1, ..., C p(N) take a point r_i of R whose G-coordinate is a^i x_i with |x_i| <= L. Two of them have the same picture of radius N and the same x_i, so with r = r_i, r' = r_j, s = j - i, g = r' r^-1 = (a^s, h):

  g maps R cut to r B_N onto R cut to gr B_N,   0 < s <= C exp(c_1 N).

<a> is at least exponentially distorted, so with (b) both coordinates of r^-1 g^l r are at most N/2 if g^l r is in R and ls <= exp(c_2 N). So by induction on l: g^l r is in R and g^l maps R cut to r B_(N/2) onto R cut to g^l r B_(N/2), as long as ls <= exp(c_2 N). If c_1 < c_2/2, this holds for l = n^k, k <= c_3 N.
*The symmetry on the side of H.* The points g^l r lie near the line over u, so the points h^l f, f the H-coordinate of r, lie near the line over A(u), and h^l moves A(u) by at most C for all these l. So h is not hyperbolic on T_H (n^k > C), and there are no inversions, as height orients the edges. It fixes a vertex w within C of A(u), and h = y^(s') with y a generator of the stabilizer of w. s' is not 0,
because the points g^l r are far apart for different l. And |hf| relative to f is at most C log s + C, so |s'| <= exp(C c_1 N), as <b> is at most exponentially distorted.
*The primes.* (c_2 and c_3 depend only on R; c_1 is chosen last.) Let k = c_4 N with c_4 <= c_3 so small that vertices at distance k from u have points of R over them in r B_(N/2). Let u' be the end of a down path of length k from u. By (1) a^(s n^k) fixes u'. So for a point r_1 of R in r B_(N/2) over u', the point g^(n^k) r_1 is in R and again over u'. So h^(n^k) moves A(u') by
at most C, and it fixes a vertex w' within C of A(u') (it also fixes w). By (2) w' is at least ek - C below w. By (1) for H, n'^(ek - C) divides s' n^k. Let v_q be the number of factors q, for a prime q. So

  (ek - C) v_q(n') <= v_q(s') + k v_q(n),   v_q(s') <= C c_1 N + C,   k = c_4 N.

Divide by k, let N go to infinity along the given radii and then c_1 to 0: e v_q(n') <= v_q(n) for every q. Exchange G and H: p is the same and e becomes 1/e. So v_q(n) = e v_q(n') for every q. With up paths and l = m^k the same argument gives v_q(m) = e v_q(m') for every q. As n' > 1, e is rational, e = i/j in lowest terms, and
n^j = n'^i, m^j = m'^i. So n = b^i, n' = b^j, m = a^i, m' = a^j for some a, b. []

## The example under the central conjecture

W = <a,b,c,d>, free product of four groups of order 2, q: W -> <a,b> kills c and d. s_v depends only on q(v). f is well defined, as the Cayley graph is a tree: f(v u) = f(v) s_v(u), and going back, s_(vu)(u) = s_v(u), because q(vu) = q(v) for u = c, d,
and a, b are fixed by s. So f is an isometry. For its graph R, the picture of radius n at v is determined by s on the interval of length 2n+1 around q(v), so p_R(n) <= Cn. Suppose f is at bounded distance from a comparison with boundedly many pictures. By the proof
of Theorem 1 this one is invariant under some K with projections of finite index. So for k in a finite-index subgroup there is a k' in W with f(kv) at bounded distance from k'f(v) for all v. Two isometries of a tree without leaves at bounded distance are equal; so f(kv) = k'f(v), and
s_(kv) = s_v for all v. So the sequence is periodic, but it is Sturmian. []

## Theorem 11

Notation of Theorem 3: X, W, M, E = G x H; mu is the invariant probability measure on X, from Theorem 3 or given. C depends only on L.

**Step 0, a free action of H.** Pass to an ergodic component of M for E. H acts properly on W, so stabilizers in H are finite. H has countably many finite subgroups, so by ergodicity almost all stabilizers are conjugate to one group F. The map W -> H/N(F) is G-invariant and M(W/G) is finite, so N(F) has finite
index in H. Replace H by N(F)/F and W by the points with stabilizer F. This does not change Omega = W/H, a space of finite measure on which G acts ergodically. In Step 1 we count pictures of the old W, with the old H.

**Step 1, Omega = K/L_1 with K compact.** Let D be the compact open set of the S in W that contain a point (x,1) with |x| <= L. Every H-orbit w meets D in at least one and at most C points; n(w) is their number, that is, the number of h with hS in D divided by |F|, for any S in w.
For t = S cut to B_N, S in D, let f_t(w) be the number of the S in w and D with S cut to B_N = t. Let F_N in L^2(Omega) be the span of these functions.

- dim F_N <= |B_L| p(N+L): move (x,1) to 1.
- g F_N lies in F_(N + C|g| + C): f_t(g^-1 w) is the sum over the S in w and D of 1/(n(w)|F|) times the number of h in H with g^-1 h S in D and (g^-1 h S) cut to B_N = t. Only h with |h| <= C|g| + C occur, and all is decided by S cut to a ball of radius N + C|g| + C.
- The union of the F_N is dense: an H-invariant f on W is the sum over S in w and D of f(S)/n(w), and f/n on D is a limit of functions that depend on finite pictures.

Let Z be the orthogonal complement in L^2(Omega) of all finite-dimensional G-invariant subspaces, and suppose Z is not 0. Let F'_N be the projection of F_N to Z. For the generators s of G, sF'_N lies in F'_(N+C'), C' depending only on L, and F'_N is not 0 for large N. Suppose liminf (1/N) log dim F'_N < log(1 + k^2/4)/C'.
Choose e < k^2/4 such that log(1+e)/C' is still larger than this liminf. Then there is an N with F'_N not 0 and dim F'_(N+C') <= (1+e) dim F'_N. Let P be the projection to F'_N. P and sPs^-1 lie under the projection to F'_(N+C'), so |sPs^-1 - P|_2 <= 2 sqrt(e) |P|_2 in the Hilbert-Schmidt norm, and 2 sqrt(e) < k. By (T) there is a
nonzero Hilbert-Schmidt operator on Z that commutes with G. So Z has a nonzero finite-dimensional invariant subspace, a contradiction.

So L^2(Omega) is a sum of finite-dimensional invariant subspaces. By Mackey Omega = K/L_1 for a compact metrizable group K, a closed subgroup L_1 and a homomorphism G -> K with dense image. The pictures are used only here.

**Step 2, from a compact action to a virtual isomorphism** (Furman, after Ioana). Choose a section: W = Omega x H with g(w,h) = (gw, a(g,w)h), H acting on the right. Pull back to V = K x H with a(g,x) = a(g,xL_1). M(V/G) is finite, and a subgroup of G that preserves a set of finite positive measure in V is finite.

*Moving on the right.* For t in K let a_t(g,x) = a(g,xt). For t near 1 the cocycles a and a_t agree on the generators on a set of measure near 1. So the indicator function of K x {1} is an almost invariant vector for the action (x,h) -> (gx, a_t(g,x) h a(g,x)^-1) of G on L^2(K x H). By (T) there is an invariant vector near it; for almost
every x take the place where its absolute value on {x} x H is largest. By ergodicity this gives a function u_t: K -> H with

  a_t(g,x) = u_t(gx) a(g,x) u_t(x)^-1,   u_t = 1 on a set of measure near 1.

So T_t(x,h) = (xt, u_t(x)h) commutes with G and with H.

*A covering group.* Let K' be the group of all pairs (t,u) with this equation, without the condition on the measure (T_t T_s lies over x -> xst, so K' maps to K with the order reversed; take inverses). Its image in K contains a neighbourhood of 1, so it is open. The kernel is the group Q of all u with a(g,x) = u(gx) a(g,x) u(x)^-1. If such a u is 1 on a
set of positive measure, it is 1, by ergodicity. So near 1 the choice of u_t is unique and multiplicative. The sets {t near 1, u = 1 up to a small measure} are the neighbourhoods of 1 of a group topology, and K' is a locally compact, second countable group that covers an open subgroup of K with discrete kernel Q.

*The cover is essentially finite.* Let K^0 be the identity component of K. K^0 is its own closed commutator group: otherwise K, modulo the closed commutator group of K^0 and a small normal subgroup, would be a compact Lie group whose identity component is a torus of positive dimension, and a finite-index subgroup of G would have an infinite abelian quotient,
against (T). So for every compact normal M_1 in K with K/M_1 a Lie group, the identity component of K/M_1 is semisimple, with finite fundamental group. Take such an M_1 inside the small neighbourhood of 1. It lifts to a compact subgroup M_1' of K'. The normalizer of M_1' in K' is open: for t near 1 all t m t^-1, m in M_1, stay in the small neighbourhood, because
M_1 is compact, and there the lift is unique and multiplicative. Replace K' by this normalizer. Its image K_3 in K is open and contains M_1, so K_3/M_1 has the same identity component as K/M_1. K'/M_1' is a Lie group that covers K_3/M_1 with discrete kernel. So its identity component is a finite cover of a compact group, hence compact. Its preimage K'' is a
compact open subgroup of K', and Q'' = Q cut to K'' is finite.

*The homomorphism.* Let K_2 be the image of K'' in K, open and of finite index, G_2 its preimage in G, V_2 = K_2 x H. The map from K'' to the functions u is continuous in measure, so there is a jointly measurable version, and by Mackey the action of K'' x H on V_2 can be made strict after a change on a null set. The map V_2 -> K_2 is equivariant, K'' is transitive on
K_2, and H is transitive and free on each fibre. So K'' x H acts transitively on V_2, and the stabilizer A of a point is finite and maps isomorphically to Q''. Its projection A_0 to H is finite. G_2 acts on V_2 and commutes with this action. So it acts through N(A)/A, N the normalizer in K'' x H. Projection to H gives a homomorphism r: G_2 -> N_H(A_0)/A_0.

- *The kernel is finite:* write V_2 = (K'' x H)/A, where G_2 acts by N(A)/A from the other side. The kernel preserves the image of K'' x A_0, a set of finite positive measure.
- *The image has finite index:* V_2 -> K''\V_2 = H/A_0 carries the finite measure on V_2/G_2 to a finite H-invariant measure on (H/A_0)/r(G_2). So this set is finite. In particular N_H(A_0) has finite index in H.

So G and H are virtually isomorphic. []

## What was not looked up

- Cited from extracts or from memory: Malone, Bowditch, W. Neumann, Deligne, the class of the Maslov cocycle; for Theorem 7, d >= 2, the exact statement of the theorem of Genevois and Tessera (their Theorem 1.18).
- For Theorem 10 the exact place of "lines go to lines" in the papers of Mosher, Sageev and Whyte.
- The original paper of Ghys, Langevin and Walczak.

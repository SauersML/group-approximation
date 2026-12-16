---
rg: 2
id: two-orbifold-representations-with-gap-given-edge-proof
kind: route
title: Induce from the kernel of a map onto PSL_2(p), using a map to a free group for the expander and a generic map to SU(2) to separate the cosets
target: two-orbifold-representations-with-gap-and-given-edge
requires: [quantum-expander-pairs-in-every-dimension]
---
Y_1 is the component of the complement of the lines gl with stabiliser G_1 that borders l.

**0. The vertex groups.** If a vertex group V is virtually cyclic, then B has finite index in V, the region of V is a strip bounded by at most two of the lines, and [V:B] <= 2. If all vertex groups were virtually cyclic, G would be amenable, which is false. So G_1 exists and contains a free group on two elements x_1, x_2. If in the amalgam case G_2 is virtually cyclic, then [G_2:B] = 2, because G is not G_1. We distinguish

- (A) amalgam, G_2 not virtually cyclic; put B^ = B;
- (B) HNN extension; put B^ = B;
- (C) amalgam, [G_2:B] = 2; put B^ = G_2.

**1. A finite quotient.** Isom(H^2) = PGL_2(R), so elements of G are given by real matrices of determinant w(g) = 1 or -1, up to sign. Let g~ = g if w(g) = 1 and g~ = ig if w(g) = -1. Then g -> +-g~ is an injective homomorphism G -> PSL_2(A), where A is a finitely generated subring of C. For infinitely many primes p there is a ring homomorphism A -> F_p that does not kill a given finite set of non-zero elements. So for infinitely many p there is a homomorphism G -> PSL_2(p) which is non-trivial on any given finite set of non-trivial elements of G. Let this set contain representatives of the finitely many conjugacy classes of elements of finite order, the elements u^j for 1 <= j <= J_0, and z^60 with z a non-trivial element of the second derived group of <x_1,x_2>; in case (A) also the corresponding element for G_2.

Let K be the kernel. K is torsion-free. *G_1 maps onto Q := PSL_2(p); in case (A) so does G_2.* By Dickson's theorem a proper subgroup of PSL_2(p) is metabelian, or isomorphic to S_4 or A_5; in the first case z would be killed, in the others z^60. We take p >= 11, so Q is simple. If w is not trivial on G_1, it is not trivial on K_1 := K cap G_1, since Q has no subgroup of index 2; the same holds for G_2 in case (A). Let S = H^2/K, a closed surface with an action of Q, and let S_1 in S be the compact surface Y_1/K_1 (with its boundary circles; its interior embeds in S, and in case (B) the boundary circles are glued in pairs). K_1 = pi_1(S_1). Since G_1 maps onto Q, all translates of Y_1 have the same image S_1. S_1 is non-orientable exactly when w is non-trivial on G_1.

*Counting.* The image B' of B in Q is cyclic or dihedral, and |B'| > J_0. The number b of boundary circles of S_1 is |Q|/|B'| or twice this. The Euler characteristic of S_1 is -|Q| e_1, where -e_1 < 0 is the rational Euler characteristic of G_1. Let J_0 >= 4/e_1. Then b <= |Q|e_1/2 and b_1(S_1) - b >= |Q| e_1/2. By choosing p large we can make this number as large as we like. So the genus (number of handles, or of crosscaps) of S_1 is as large as we like. Circles in S that are images of the lines gl are at least 2 in number, and in case (C) the strips give at least 2 pieces of S, since |Q| is much larger than the order of B' and, in case (C), of the image of G_2, which is at most 2|B'|.

**2. Homology.** Let I be the image of H_1(S_1;Q) in H_1(S;Q) (coefficients: rational numbers). The kernel of this map is contained in the image of H_1(boundary), so dim I >= b_1(S_1) - b. *The group Q acts non-trivially on I*: otherwise I would be a quotient of the coinvariants H_1(G_1;Q), whose dimension is bounded independently of p. So I (x) C contains a non-trivial irreducible representation of PSL_2(p). Its dimension D is at least (p-1)/2, and its character is at most (1+p^(1/2))/2 in absolute value off the identity. For f in Q, f not 1, the multiplicity of any eigenvalue of f is at most D/2 + (1+p^(1/2))/2. So for large p

(2.1) f - 1 and f + 1 have rank more than 10 on I, for each f in Q, f not 1.

Choose five disjoint one-holed tori H_2,...,H_6 in the interior of S_1 whose complement in S_1 is connected, and non-orientable if S_1 is, with as many remaining handles or crosscaps as needed below. Let W be the span of the H_1(H_j;Q); it has dimension 10. By (2.1), for each f in Q, f not 1, there is an element z_f of K_1 with class x in I such that x - f^-1x and x + f^-1x are not in W (two proper subspaces of I do not cover the lattice of classes of elements of K_1).

**3. A map to a free group of rank 6.** Let S^ be S with each H_j replaced by a disc, so H_1(S^;Q) = H_1(S;Q)/W. Choose a surjective homomorphism H_1(S^;Z) -> Z that does not vanish on the images of the finitely many classes x -+ f^-1x. It is given by algebraic intersection with a co-oriented simple closed curve A_1 with connected complement in S^. (Take a co-oriented multicurve dual to the class with the least number of components. If a component of its complement has two sides that are both outgoing or both incoming, a band sum along an arc in it reduces the number. So each complementary component has at most one outgoing and one incoming side, and the k curves are arranged cyclically or in a segment. In the second case the class is 0. In the first it is divisible by k, so k = 1.) We may assume that A_1 avoids the discs. Let A_j in H_j be a non-separating curve, j = 2,...,6, co-oriented. The complement of A_1,...,A_6 in S is connected. Reading off the crossings of loops with these curves gives a homomorphism phi: K -> F_6. On homology it is given by the intersection numbers with the A_j. So

(3.1) for f in Q, f not 1: phi(z_f) and phi(f^-1 z_f f) have classes in Z^6 that are neither equal nor opposite;

(3.2) phi(K_1) is a free group of rank at least 5, because the coordinates 2,...,6 map K_1 onto Z^5.

(In (3.1) f also denotes a representative in G_1; another choice changes f^-1z_f f by a conjugation in K_1.)

**4. A map to a free group of rank 3.** B^ cap K is infinite cyclic; let v_1 be a generator. In cases (A) and (B) v_1 represents a boundary circle of S_1. In case (C) it represents the core of the image T in S of the strip of G_2; T is an annulus if v_1 is in B, and a Moebius band, with w(v_1) = -1, if not. *There is a simple closed two-sided curve A in S that meets the circle v_1 exactly once, is disjoint from H_2,...,H_6 and meets S_1 in at most two arcs, such that the complement S_1' of A, A_2 and A_3 in S_1 is connected, and, if S_1 is non-orientable, contains an orientation-reversing loop outside the H_j.* We use: in a connected surface with boundary, after removing finitely many disjoint arcs that do not disconnect it, one can join two given boundary points by an embedded arc that does not disconnect it, provided the points are on different boundary circles or the surface has a handle or crosscap left; and in a non-orientable surface with a crosscap to spare one can choose the arc so that it does or does not reverse the orientation.

- Case (A). S = S_1 cup S_2 with S_2 connected, and they have at least two circles in common. A goes from v_1 through S_1 to another common circle and through S_2 back. If S is non-orientable, then S_1 or S_2 is, and we choose the arc there so that A is two-sided.
- Case (B). Both sides of each circle belong to S_1. If S is orientable or S_1 non-orientable, one arc in S_1 from one side of v_1 to the other is enough. Otherwise w = 1 on G_1 and w(t) = -1, so the orientation of S_1 is reversed at each circle, and we let A cross v_1 and one other circle; it has two arcs in S_1.
- Case (C). The same, with the pieces T in place of the circles: if T is an annulus, it joins two different boundary circles of S_1. If S is orientable or S_1 non-orientable, one arc in S_1 is enough; otherwise w = 1 on G_1 and w = -1 on G_2 \ B, crossing any piece T reverses the orientation of S_1, and we let A cross T and a second piece. If T is a Moebius band, A crosses T, a second piece T' and S_1 twice; if S_1 is orientable, A is two-sided for the same reason, otherwise we choose the arcs suitably.

Reading off the crossings with A, A_2, A_3 gives pi: K -> F_3 = <z_0,z_1,z_2> such that, with the base point in S_1 near v_1 and suitable co-orientations (another base point for phi only changes phi by a conjugation), pi(v_1) = z_0, and there are k_1, k_2 in K_1 with pi(k_i) = z_i. As S_1' is connected and at most four arcs and curves were removed, pi restricted to K_1 factors through a free group of rank at most 4, so pi(K_1) has rank at most 4. There are elements of K_1 with trivial image under pi as follows: k_4, a loop that runs to H_4 and once across A_4; and, if w is not trivial on G_1, an element k_5 with w(k_5) = -1. Let i_4: K -> Z be the intersection number with A_4: i_4(v_1) = 0, i_4(k_4) = 1, and w(k_4) = 1.

**5. The kernels are large.** Let N = K_1 cap ker pi. For f in G_1 let N_f = N cap fNf^-1 and D_f = N_f cap [K,K]. These are normal subgroups of K_1. *phi(D_f) is not abelian.* First, phi(N) is not 1; otherwise phi on K_1 would factor through pi(K_1), against (3.2). Similarly phi(fNf^-1) is not 1; otherwise k -> phi(fkf^-1) on K_1 would factor through pi(K_1), but its image is phi(K_1). In a free group, two non-trivial normal subgroups of a non-abelian subgroup do not commute. So phi(N_f), which contains [phi(N),phi(fNf^-1)], is not 1, and phi(D_f), which contains [phi(N_f),phi(K_1)], is not 1. A non-trivial normal subgroup of the non-abelian free group phi(K_1) is not abelian.

**6. A generic map to SU(2).** Choose a homomorphism F_6 -> SU(2) that is injective and such that its composition r with phi satisfies |Tr r(z_f)| not equal to |Tr r(f^-1z_f f)| for all f in Q, f not 1. This is possible: injectivity excludes countably many proper real-analytic subsets of the connected manifold SU(2)^6, and each of the other conditions excludes one more. The latter are proper subsets, because for diagonal matrices diag(e^{it_j},e^{-it_j}) one has Tr^2 = 2 + 2cos(2<t,y>), with y in Z^6 the class of the element, and (3.1) holds.

*(6.1) For f in G_1 outside K, r and r^f := r(f^-1 . f) are irreducible and inequivalent on D_f; and r is irreducible on D_1 = N cap [K,K].* By 5, r(D_f) contains a non-abelian free group, so its closure is SU(2). The same holds for r^f, since f^-1D_f f = D_{f^-1}. Suppose r^f(k) = X r(k) X^-1 for all k in D_f, X unitary. Let k in K_1. Conjugation by k maps D_f to itself, and comparing the two sides we see that r(k)^-1 X^-1 r^f(k) X commutes with r(D_f). So it is 1 or -1, and |Tr r^f(k)| = |Tr r(k)| for all k in K_1. This contradicts the choice for k = z_f.

**7. The representations.** Let b^ be the representation b of B^ = B on C^m in cases (A), (B), and the representation of B^ = G_2 induced from b, on C^m + C^m, in case (C), and let m^ be its dimension. Let w_1, w_2 in U(m^) be as in `quantum-expander-pairs-in-every-dimension`. Let e_0 in C^2 be a unit eigenvector of r(v_1), with eigenvalue o_0. Define on C^2 (x) C^{m^}

S_q(k) = exp(i q_0 q i_4(k)) r(k) (x) R(pi(k)), R(z_0) = o_0^-1 b^(v_1), R(z_1) = w_1, R(z_2) = w_2,

for k in K, where 0 < q_0 <= 1 is so small that (if there is k_5) |exp(iq_0q i_4(k_5)) + exp(iq_0q' i_4(k_5))| >= 1 for 0 <= q, q' <= 1. Let s_q be induced from S_q. Its dimension is nm with n = 2|Q| or 4|Q|.

*Part 1.* S_q(v_1) acts on e_0 (x) C^{m^} as b^(v_1). So the restriction of s_q to B^ contains the representation induced from the restriction of b^ to <v_1>, on the blocks belonging to B^K/K. It contains b^, embedded by y -> |B^/<v_1>|^(-1/2) sum_x x (x) e_0 (x) b^(x)^-1 y, x running over B^/<v_1>. In case (C) restrict this embedding to the first summand C^m, on which B acts by b. The result is v; it does not depend on q.

*Part 4.* In case (A) there is g_2 in G_2 outside BK, since G_2 maps onto Q and B does not; s_q(g_2) maps the blocks of BK/K to other blocks. In case (C) take g_2 in G_2 outside B; b^(g_2) exchanges the two summands.

*Parts 2 and 3.* Let Y satisfy ||s_q(g)Y - a(g)Ys_{q'}(g)||_2 <= d_0 for g in E_1. Then the same holds with C d_0 for any fixed finite set of g in G_1. Choose representatives in G_1 of the cosets G/K. Let Y_{gh} be the blocks of Y. For k in K_1, inserting gkg^-1,

||S_q(k)Y_{gh} - a(k)Y_{gh}S_{q'}(f^-1kf)||_2 <= C d_0, f = g^-1h, for k in a fixed finite subset of K_1.

(i) f not in K. For k in D_f we have a(k) = 1, i_4(k) = i_4(f^-1kf) = 0, since [K,K] is normal in G, and pi(k) = pi(f^-1kf) = 1. So (r(k) (x) 1) Y_{gh} is close to Y_{gh}(r^f(k) (x) 1). By (6.1) the linear map M_2 -> sum of copies of M_2, y -> (r(k)y - y r^f(k))_k, is injective for a suitable finite set of k in D_f, so it is bounded below, and this remains true with the same constant after tensoring with M_{m^} and the Hilbert-Schmidt norm. Hence ||Y_{gh}||_2 <= C d_0.

(ii) g = h. In the same way k in D_1 gives ||Y_{gg} - 1 (x) y_g||_2 <= C d_0 for some y_g. The element k_4 now gives |exp(iq_0q) - exp(iq_0q')| ||y_g||_2 <= C d_0. This proves part 3. Let q = q'. If a = w is not trivial on G_1, then k_5 gives ||y_g||_2 <= C d_0, which is the second statement of part 2. Otherwise a = 1 on G_1, and k_1, k_2 give ||[w_i,y_g]||_2 <= C d_0. So y_g is within C d_0 of a scalar l_g. Elements of G_1 permute the blocks transitively, so the l_g differ by at most C d_0, and Y is within C d_0 of a scalar.

**8. The last statement.** Composing pi with the exponent sum of z_0 gives a homomorphism K -> Z with v_1 -> 1. So there are characters of K with arbitrary value at v_1. Let B cap K = <u^j>, a power of v_1. Choose a character x of K with x(u^j) = o^j. The representation of G induced from x has dimension |Q|. Its restriction to B contains the representation induced from the restriction of x to <u^j>, hence the one induced from the character u -> o of <u>. QED

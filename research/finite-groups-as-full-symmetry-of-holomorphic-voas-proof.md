---
rg: 2
id: finite-groups-as-full-symmetry-of-holomorphic-voas-proof
kind: route
title: "Proof: a finite graph with symmetry group G, a tensor power of the moonshine module over its points and edges, and an orbifold by the monster times copies of M24"
target: finite-groups-as-full-symmetry-of-holomorphic-voas
requires: []
---

Statement as on the page `finite-groups-as-full-symmetry-of-holomorphic-voas`. The proof uses (R1) below, which rests on a preprint.

## Results used

(R1) A. Riesen, arXiv 2611.03611v1 (2 Nov 2026), Theorem 1.4: V strongly rational, K finite => V^K strongly rational.
     (R1) follows from McRae, Comm. Math. Phys. 383 (2021) 1939-2019, arXiv 1910.13226, Corollary 4.23 (V^K is strongly rational if it is C2-cofinite), and Corollary 7.1 of
     Riesen's preprint, version 1 (V^K is C2-cofinite), which is not refereed as far as we know. Two AI readers of this project read the proof of Corollary 7.1 line by line and
     found it correct, taking theorems of Li and Noether as quoted there. For solvable K: Miyamoto; Carnahan-Miyamoto. Our K is not solvable, so the preprint is needed.
(R2) V holomorphic, K finite in Aut(V), V^K strongly rational, and (V3): every irreducible V^K-module but V^K has positive lowest weight. For every g in K there is one irreducible g-twisted module V(g)
     (Dong-Li-Mason); every irreducible V^K-module lies in some V(g) (Dong-Ren-Xu); and Rep(V^K) = Z(Vec_K^w) as a braided
     category for a class w in H^3(K, C*), with V as the algebra whose module category is Vec_K^w (Kirillov; Dong-Ng-Ren, arXiv 2108.05225, Theorem 6.2(4),
     which assumes (V3)). (V3) holds as soon as V(g) has positive lowest weight for every g not 1, because the parts of V but V^K have weight >= 1.
     The statements on V(g) do not need (V3); those on Rep(V^K) and w do.
     Restricting K to a subgroup restricts w; tensor products of VOAs add w.
(R3) Extensions of V^K inside this setting = connected etale algebras with trivial twist in Rep(V^K) (Huang-Kirillov-Lepowsky).
     In Z(D), D fusion, the Lagrangian algebras A correspond to the indecomposable D-module categories M, and the category of
     A-modules is the dual D*_M (Davydov-Mueger-Nikshych-Ostrik).
(R4) For D = Vec_K^w these are M(H,psi), H <= K up to conjugation, psi a trivialization of w on H (Ostrik).
(R5) Galois correspondence: L finite, faithful on a simple VOA V: the subVOAs between V^L and V are the V^{L'}, L' <= L, and L'
     is the pointwise stabilizer of V^{L'} (Dong-Mason; Hanaki-Miyamoto-Tambara).
(R6) Moonshine module V#: holomorphic, c = 24, V#_1 = 0, Aut(V#) = M (Monster), V#_2 = C omega + an irreducible 196883;
     T_m is a Hauptmodul for every m in M (Frenkel-Lepowsky-Meurman, Borcherds). M has trivial Schur multiplier (Griess).
     (The class w of M on V# has order 24, Johnson-Freyd, arXiv 1707.08388; not needed, see Lemma 2.)
(R7) Permutations: V holomorphic, 24 | c, P <= S_k any subgroup such that the fixed points of P and of S_k on the k-th tensor power are rational: the class of P is
     trivial. Evans-Gannon, arXiv 1804.11145, section 4.8. Theorem 4(a) is printed for solvable P, but its proof defines the class by the associator of the
     twisted modules, reduces to P = S_k by restriction, ends "We conclude that [w] = 1", and adds: "Note that the only place we used solvability of G is in
     learning (V^k)^G is completely rational, so we obtain more generally that Mod((V^k)^G) = D^1(G) whenever 24|c and we know (V^k)^G is completely
     rational." By (R1) both are. (Second way, for M24 only: H^3(M24,C*) = Z/12 restricts injectively to a cyclic group of class 12B, and there the weights of
     the twisted module lie in (1/12)Z.)
(R8) M24: simple, Out = 1, trivial Schur multiplier; on 24 points the point stabilizer M23 is its own normalizer, and every
     non-identity element moves at least 16 points.
(R9) Frucht (1949): G is the automorphism group of a finite connected simple graph with all degrees 3.

## Lemma 2 (the graph)

For every N there are infinitely many finite connected simple graphs Gamma = (X,E), all degrees at least 2, with Aut(Gamma) = G and
N dividing |X| + 24|E|.

Proof. Gamma_0 as in (R9), v vertices. Take a cycle 0,1,...,a-1, a set I of at least 3 numbers in {2,...,a-2} with I not equal to a - I,
and the chords {0,i}, i in I. Join the vertex 0 to all vertices of Gamma_0. The vertex 0 is the only one of degree more than 4, so
every automorphism fixes it. Without it there remain Gamma_0 (all degrees 3) and the path 1,...,a-1; an automorphism keeps both. On
the path it is the identity or the flip i -> a-i, and the flip does not keep the neighbours of 0. So Aut(Gamma) = Aut(Gamma_0) = G.
|X| = v + a, |E| = 3v/2 + v + a + |I|, so |X| + 24|E| = 61v + 25a + 24|I|. As 25 - 24 = 1, it is enough to
take a = -61v and |I| = 61v modulo N, with |I| at least 3, a large, and I not equal to a - I. QED

## Lemma 1 (lifting)

V holomorphic, K <= Aut(V) finite with no abelian normal subgroup except 1, and V(g) of positive lowest weight for every g in K, g not 1. Then every automorphism s of V^K is the restriction
of an automorphism of V. So Aut(V^K) = N(K)/K, N the normalizer in Aut(V).

Proof. Let C = Rep(V^K) = Z(Vec_K^w) and A = V as an algebra in C. Twisting by s is a braided autoequivalence F of C; it takes A
to a Lagrangian algebra F(A), whose module category is again pointed (every simple object invertible), being equivalent to that of
A. Let F(A) belong to M(H,psi). The simple objects of the dual category are given by double cosets HgH and irreducible projective
representations r of H ^ gHg^-1, with dimension [H : H ^ gHg^-1] dim r. All are 1, so H is normal; for g = 1 the cocycle is
trivial and all irreducible representations of H have dimension 1, so H is abelian. So H = 1, and F(A) is isomorphic to A as an
algebra. That is an automorphism of V which restricts to s (or its inverse). It normalizes K, because K is the pointwise
stabilizer of V^K in Aut(V): an automorphism of V over V^K is an automorphism of the algebra V in the subcategory Rep(K) of C, where V is the algebra of
functions on K, and those are the translations by K. QED

## Construction

Graph Gamma: as in Lemma 2 with N = |M|, vertices X, edges E, Aut(Gamma) = G. T = M24.
Points: Omega = union of Omega_x (24 points, x in X) and Omega_e = Omega_x x Omega_y (576 points, e = {x,y} in E).
Orbits: O runs over these |X| + |E| sets. n = |Omega| = 24(|X| + 24|E|), a multiple of 24|M|.
V = tensor power of V# over Omega, central charge 24n, holomorphic. For a set S of orbits, V_S = the factors in S.
P = product over x in X of T_x = T. T_x acts on Omega_x, and on Omega_e by its coordinate when x is an end of e.
K = M x P: m in M acts by the same m on all factors; P permutes the factors. K acts faithfully.
K is a direct product of nonabelian simple groups. So: K is perfect; it has no abelian normal subgroup but 1; so do its images
K_S in Aut(V_S). H^2(K, C*) = 0 (Kuenneth, both multipliers are trivial).

**Weights.** Let g = (m,p) in K. V(g) is a tensor product over the cycles of p on Omega. A cycle of length k contributes lowest
weight k - 1/k + h(m^k)/k, h(m) the lowest weight of V#(m): the trace of g on these k factors is T_{m^k}(k tau); put
-1/tau for tau.
h(1) = 0, and h(m) >= 1/2 for m not 1. Proof: T_m(-1/tau) starts with q^{h-1}, up to a constant. Let Gm be the invariance group of T_m, a
discrete group commensurable with SL_2(Z), containing t: tau -> tau + 1, which generates the stabilizer of infinity. If T_m has no pole
at 0 then h >= 1. If it has one, then 0 = d(infinity) with d in Gm, as a Hauptmodul has one simple pole; so S = d A with
A(tau) = u tau + b, u > 0, and T_m(S tau) = T_m(u tau + b), so h = 1 - u. As a matrix d = (0, -sqrt u; 1/sqrt u, -b/sqrt u). Discreteness and t in Gm give
1/sqrt u >= 1 (Shimizu), so u <= 1. Suppose u > 1/4. For an integer k the element d t^k has trace (k-b)/sqrt u; choose |k-b| <= 1/2: the trace is less than 1
in absolute value, so the element is elliptic, of finite order; trace^2 is rational (commensurability) and an algebraic integer, so an
integer, so 0: b is an integer, and we may take b = 0. Then d t has trace 1/sqrt u in [1,2): again 1/u is an integer, so u = 1, 1/2 or 1/3.
If u = 1, S is in Gm, so T_m is SL_2(Z)-invariant, T_m = J, m has trace 196884 on V#_2 and m = 1. Otherwise u <= 1/2.
Since k - 1/k >= 3k/4 for k >= 2: if m is not 1, the lowest weight of V(g) is at least n/2 >= 12; if m = 1 and p is not 1, at least
16 points move and it is at least 12. On a single orbit O the lowest weight is >= 0, and it is 0 only if g acts trivially on V_O:
(**).
So (V3) holds for K on V and for K_S on every V_S, and Lemma 1 and (R2) may be used for them. (This paragraph uses only T_g and its transform.)

**The class w of K on V is 0.** For M and M24, H^i(., Z) = 0 for i = 1, 2, 3 (perfect; trivial multiplier). By Kuenneth
H^4(K, Z) is the direct sum of H^4(M, Z) and one H^4(T_x, Z) for each x. So w is fixed by its restrictions to M and to T_x. On M it
is n times the class of V#, and |M| kills H^3(M, C*), so it is 0. On T_x it is 0 by (R7).

**W.** As w = 0, let W be the Lagrangian algebra M(K,1) in Rep(V^K) = Z(Vec_K). Its module category is Rep(K). Because H^2(K,C*) = 0
it is the only Lagrangian algebra whose module category M has just one simple object: (*).
All quantum dimensions are positive by (V3), so the twist of Rep(V^K) is the usual one of Z(Vec_K); W is a sum of objects [g,1], of twist 1.
So W is an extension of V^K, holomorphic, of central charge 24n, and as V^K-module it lies in the sum of the V(g), g in K, with
part V^K in V(1) = V.
[As an object W is the sum of [g,1] over the conjugacy classes of K, Evans-Gannon, section 3.3; [1,1] is V^K.]

**Low weights of W.** So W and V^K agree below weight 12. W_0 = C, W_1 = 0, W is of CFT type, and
W_2 = (V_2)^K = span of omega_O, O an orbit, where omega_O is the sum of the conformal vectors of the factors in O
[M leaves only C omega in V#_2; P leaves the orbit sums].

## Aut(W) -> Aut(Gamma)

Step 1. omega_O/2 are the primitive idempotents of the algebra W_2 (product a_(1)b), an algebra C + ... + C. So each a in Aut(W)
permutes the omega_O, and keeps their central charges 24|O|. As 24 and 576 differ, a permutes X and permutes E.

Step 2. For a set S of orbits let W_S = the vectors of W of weight 0 for the conformal vector sum of omega_O, O not in S; by
positivity this is the commutant of that conformal vector, a VOA with conformal vector omega_S. a(W_S) = W_{aS}.
Let S = {x,e}, x a vertex, e an edge, whether or not x lies on e. By (**), a vector of W_S from V(g) needs g trivial on every V_O,
O not in S. Any such O gives m = 1. For y not x, Omega_y is not in S, so t_y = 1. x lies on an edge e' not e (degree at least 2), so
t_x = 1. So g = 1 and W_S = (V_S)^K = V_S^{K_S}. The same for S = {O}.

Step 3. Incidence is kept. Identify V_S with (24 factors) x (24 x 24 factors), T^3 acting. If x is on e, the group is
M x {(t,t,u)}, if not it is M x T^3. By (R5) the fixed points of the smaller group are strictly more, so the graded dimension of W_S
is one fixed series if x is on e and another one if not. So a gives an automorphism of Gamma. This is a homomorphism
r: Aut(W) -> Aut(Gamma) = G.

## r is onto

c in Aut(Gamma) permutes Omega in the evident way (Omega_x -> Omega_cx, Omega_e -> Omega_ce); this permutation, as an automorphism
of V, commutes with M and normalizes P, so it restricts to an automorphism s of V^K. The autoequivalence F of Rep(V^K) given by s
fixes the algebra V. The number of simple objects of the module category M of a Lagrangian algebra L is dim Hom(V, L), and F keeps it. By (*) F(W) = W
as algebras. So s extends to an automorphism of W, and r of it is c.

## r is one-to-one

Let a be in the kernel: a fixes every omega_O, so a(W_S) = W_S for all S.

Step 4. a is the identity on W_S for S = {x,e}, e = {x,y}. K_S = M x T_x x T_y has no abelian normal subgroup but 1 and V_S is
holomorphic, so by Lemma 1 a|W_S is the restriction of b in Aut(V_S) normalizing K_S. Aut(V_S) = M wr S_600 [the algebra B = V#_2 is indecomposable: M permutes the units of its indecomposable ideals, at most 196884 of them, fewer than the index
of any proper subgroup of M, so it fixes them, but it fixes only C omega in B. So the ideals B_i of (V_S)_2 are permuted by every automorphism, and with
them the factors V#, each being the commutant of the conformal vectors of the others.]
b fixes omega_x and omega_e, so b = (m_i) pi with pi in Sym(Omega_x) x Sym(Omega_e). pi normalizes the permutation group T_x x T_y on the
600 points. Conjugation by pi keeps T_y, the kernel on Omega_x, and so also T_x, its centralizer. Out(T) = 1, so after changing pi
by an element of T_x x T_y it centralizes T_x x T_y. On each of the two orbits the point stabilizer (M23; M23 x M23) is its own
normalizer, so the centralizer is trivial, and pi is in T_x x T_y. Changing b by an element of K_S, b = (m_i). It normalizes K_S, so
also K_S ^ M^600 = the diagonal M: m_i h m_i^-1 is independent of i for every h, so m_i^-1 m_j is in the centre of M, which is 1.
So b is in the diagonal M, inside K_S, and a|W_S = 1.

Step 5. The W_S, S = {x,e} with x on e, generate V^K. Let D be the subVOA they generate; D lies in V^K. Let K_O be the image of K in
Aut(V_O), and L = the product of all K_O, finite, faithful on V. V^L = tensor product of the V_O^{K_O}; every orbit O is in such an S and
V_O^{K_O} lies in V_S^{K_S} = W_S. So V^L <= D, and by (R5) D = V^{L'}, L' the set of l = (l_O) in L that are trivial on each W_S; for
these (l_x, l_e) is in K_S by (R5): the M-parts of l_x and l_e are equal, and so are their T_x-parts. Gamma is connected, so all M-parts
are equal, and l is in K. So L' = K and D = V^K.

Step 6. So a is trivial on V^K. Let A = W in C = Rep(V^K). a is an automorphism of the algebra A. Let A_a be A as a bimodule with left
action twisted by a. It is an invertible bimodule. The bimodules of A in C = Z(D') , D' = Rep(K) = the category of A-modules, form
D' x D'^op (Etingof-Gelaki-Nikshych-Ostrik, Tensor Categories, 7.12 and 7.13: Z(D') is the dual of D' x D'^op for the module category D', and the double dual is
the category itself). Its invertible objects are pairs of linear characters of K, and K is perfect: so A_a = A as a bimodule. Such an
isomorphism f has f(z) = f(1) z and f(z z') = a(z) f(z'), with f(1) in Hom(1,A) = C, not 0. So a(z) = z. QED

## Not a tensor product

If W = W' x W'' with both not C, then W' x 1 lies in W, so W' has weights >= 0 and W'_0 = C, and the same for W''. The conformal vector of W' is an idempotent of W_2 (times 2), so it is omega_S for a set S of orbits,
not empty and not everything. Take the vector z = sum over a basis b of the 196883 in the first factor of one orbit in S, times the dual
basis in a factor of an orbit not in S, summed over K. It is in V^K, not 0, of weight 2 for S and 2 for the rest. But the vectors of
weight (2,2) in W' x W'' are products of vectors of W_2, so combinations of omega_O x omega_O'. Contradiction.

## Traces

W is holomorphic, strongly rational, c = 24n; T_g is a modular function on a congruence subgroup (Dong-Li-Mason; Dong-Lin-Ng).

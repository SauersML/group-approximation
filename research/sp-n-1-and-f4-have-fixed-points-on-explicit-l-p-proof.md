---
rg: 2
id: sp-n-1-and-f4-have-fixed-points-on-explicit-l-p-proof
kind: route
title: "Averages contract by property (T), so there is a harmonic primitive; a combination of its second derivatives without curvature makes it constant; from L^p to measure preserving actions on L^q by Marrakchi and de la Salle"
target: sp-n-1-and-f4-have-fixed-points-on-explicit-l-p
requires: []
---

Step 1 is a short proof for actions that preserve a measure. It needs nothing from other pages. Steps 2 and 3 pass from there to all isometric actions. An older proof of Step 1 is at the end.

## Step 1. Fixed points for actions that preserve a measure

G = Sp(n,1), n >= 2; for F_4(-20) see 1.5. Gamma is a torsion-free cocompact lattice in G that acts on a measure space (X,m) and preserves m. H is a Hilbert space with real scalars (a complex one is also a real one) and E = L^r(X;H). pi is an action of Gamma on E by linear isometries with |pi(c)f|(x) = |f(c^-1 x)| for almost every x. a is a cocycle: a(cd) = pi(c)a(d) + a(c).

**Proposition.** If 2 < r and, with s = r - 2,

    ((n+2) s)^2 < 4 (n+1) ((4n-1) s + 4n),        (*)

then the affine action f -> pi(c)f + a(c) has a fixed point.

(*) says r < r*(n): the difference of the two sides is a quadratic polynomial in s with one positive root, r*(n) - 2. For F_4(-20) the same holds for r < r*(F) = (26 + 4 sqrt 33)/3. Invariant sets of finite measure are allowed.

### Why it is true

Take an average over a large ball in N = G/K. It commutes with the Laplacian. By property (T) it contracts the equivariant functions with values in the part of E without invariant vectors. So there is an equivariant function u : N -> E that is equal to its own average, and u is harmonic.

For a harmonic function the second derivative h = Ddu has two parts under the quaternions, h1 and h2. There is one combination of h and its rotated copies whose divergence contains no curvature. Integrated against du with the weight |du|^s it gives a form in h that is positive as long as (*) holds. So h = 0, then du = 0, and u is constant. Its value is the fixed point.

No heat flow, no interpolation and no induced representation is used.

### 1.1 The part without invariant vectors

For w, f in E put <w|f> = int |w|^(r-2) <f,w> dm. This is the derivative of ||.||^r / r at w in the direction f, so <pi(c)w | pi(c)f> = <w|f>. Let M be the set of all f with <w|f> = 0 for every invariant w. It is a closed invariant subspace.

(a) *a(c) is in M.* For invariant w the map c -> <w|a(c)> is a homomorphism from Gamma to R. It is 0 by (T).

(b) *There are a finite set Q in Gamma and e > 0 such that for each f in M some q in Q has ||pi(q)f - f|| >= e ||f||.* (Bader, Furman, Gelander, Monod.) The Mazur map f -> |f|^(r/2-1) f is a bijection from E to L^2(X;H). It is uniformly continuous on balls, and so is its inverse. It carries pi to an action pi_2 on L^2 by isometries that fix 0: the distance of two images depends only on |f|, |g| and <f,g> at each point, and pi moves these by the action on X. By Mazur and Ulam pi_2 is linear over the real numbers. Let f in M be a unit vector that is almost invariant. By (T) its image is near an invariant vector of L^2, so f is near an invariant w in E. The function ||.||^r is convex, so <w|f> = 0 gives ||w - f|| >= ||w||. Then 1 = ||f|| <= ||w|| + ||w - f|| <= 2 ||w - f||, a contradiction.

### 1.2 Averages contract

Let p >= 0 be smooth on G with compact support, bi-invariant under K, with integral 1, and put (P F)(g) = int p(k) F(gk) dk. D is a fundamental domain of Gamma in G with compact closure. Let p > 0 on 1 and on all g^-1 q g with g in the closure of D and q in Q.

**Lemma 1.** There is c < 1 such that int_D ||PF||^r <= c int_D ||F||^r for all continuous F : G -> M with F(cg) = pi(c)F(g).

*Proof.* Let V(g) = int p(k) ||F(gk) - PF(g)||^r dk. In E there is Clarkson's inequality

    ||x+y||^r + ||x-y||^r <= 2^(r-1) (||x||^r + ||y||^r).

Take x = F(gk), y = PF(g) and integrate with the weight p. As int p(k) ||F(gk) + PF(g)||^r dk >= ||2 PF(g)||^r,

    V <= 2^(r-1) (P(||F||^r) - ||PF||^r).

The averages at g and at qg use the same values F(l), with the weights p(g^-1 l) and p((qg)^-1 l). For g in D and q in Q these have a common mass of at least c0 > 0. So c0 ||PF(qg) - PF(g)||^r <= 2^(r-1) (V(g) + V(qg)) = 2^r V(g). The left side is c0 ||pi(q)PF(g) - PF(g)||^r, and by (b) it is at least c0 e^r ||PF(g)||^r for some q. Hence ||PF||^r <= C (P(||F||^r) - ||PF||^r) on D. Integrate over D: ||F||^r is invariant under Gamma and G is unimodular, so int_D P(||F||^r) = int_D ||F||^r. []

**The harmonic function.** Choose chi >= 0 continuous with compact support and sum_c chi(c^-1 g) = 1. Then u0(g) = sum_c chi(c^-1 g) a(c) has values in M and u0(cg) = pi(c)u0(g) + a(c). The difference e0 = Pu0 - u0 is equivariant for pi, so the norms of P^j e0 in L^r(D) decay like c^(j/r). At each point ||PF|| is at most a constant times int_D ||F||, because the support of p meets finitely many translates of D. So the series converges uniformly, and u = u0 + sum_j P^j e0 is continuous with values in M,

    u(cg) = pi(c)u(g) + a(c),   Pu = u.

As p is invariant under K from the left, u is a function on N. It is smooth. In rank one K g K = K g^-1 K, so p(g^-1) = p(g), and Lap u is the average of u over Lap p. This average is equivariant for pi, because Lap p has integral 0. Averages over functions that are bi-invariant under K commute (Gelfand). So P(Lap u) = Lap(Pu) = Lap u, and Lemma 1 gives Lap u = 0.

### 1.3 The combination without curvature

N has curvature between -4 and -1. B = du and h = Ddu, so h is symmetric with trace 0, with values in E. For a unit q in {i, j, k} put h_q(a,b) = h(aq, bq); the sum over the three does not depend on the local choice. Sums over a and b run over an orthonormal basis of the tangent space, which is H^n for the quaternions H. Then

    sum_a D_a h(a,b) = -(4n+8) B(b),    sum_a D_a h_q(a,b) = 4n B(b).

The first is the Ricci curvature, as Lap u = 0. For the second let J be the map a -> aq. It is skew, so only commutators of derivatives remain:

    sum_a D_a h_q(a,b) = 1/2 sum_a (R(a,Ja)B)(Jb) = -1/2 sum_a B(R(a,Ja)Jb).

The curvature tensor of N is

    R(u,v)w = -( <v,w>u - <u,w>v + sum_J ( <Jv,w>Ju - <Ju,w>Jv + 2<u,Jv>Jw ) ),

where J runs over the three maps. In the sum of R(a,Ja)w over a the first two terms give 2 Jw. The terms of J itself give (8n+2) Jw, and those of the other two maps -2 Jw each. So 1/2 sum_a R(a,Ja) = 4n J, and as JJ = -1 the result is 4n B(b).

Hence for

    A = 3n h + (n+2) (h_i + h_j + h_k)

the divergence sum_a D_a A(a,.) is -3n(4n+8) B + 3(n+2)4n B = 0.

The vector field a -> int_X |B|^s <A(a,.), B> dm on N is invariant under Gamma. Here |B| is the norm of B at a point of X, over all directions. The function |B|^s <A,B> of the pair (A,B) is C^1 and its derivative is bounded by a constant times |(A,B)|^(r-1), so one may differentiate under the integral. Integrate the divergence over N/Gamma:

    0 = int int ( |B|^s <A,h> + s |B|^(s-2) sum_a <A(a,.),B> <h(a,.),B> ).        (1)

**Lemma 2.** If (*) holds there is d > 0 such that the integrand in (1) is at least d |B|^s |h|^2.

So |B|^s |h|^2 = 0 almost everywhere. Now take h in the place of A. Its divergence is -(4n+8)B, so

    (4n+8) int int |B|^(s+2) = int int ( |B|^s |h|^2 + s |B|^(s-2) sum_a <h(a,.),B>^2 ) <= (1+s) int int |B|^s |h|^2 = 0.

So B = 0, u is constant, and pi(c)u + a(c) = u for all c. []

### 1.4 The inequality at one point: proof of Lemma 2

This is about one point of N and one point of X. V = H^n, B : V -> H linear, h : V x V -> H bilinear, symmetric, with trace 0.

The map Pi h = (h + h_i + h_j + h_k)/4 is an orthogonal projection. Put h1 = Pi h and h2 = h - h1. Then h_i + h_j + h_k = 3 h1 - h2, so

    A = 6(n+1) h1 + 2(n-1) h2.

Let x1(a) = <h1(a,.),B> and x2(a) = <h2(a,.),B>, vectors in V.

**Lemma 3.** |x1|^2 <= (n-1)/(4n) |h1|^2 |B|^2 and |x2|^2 <= 3/4 |h2|^2 |B|^2.

*Proof.* For g in V let T(a,b) = <g,a> B(b), so |T| = |g||B|. As a -> aq is skew, sum_a <g,a><g,aq> = 0, so <T,T_q> = 0. Hence |Pi T|^2 = |T|^2/4 and |T - Pi T|^2 = 3/4 |T|^2.

For x2 take g = x2. Then |x2|^2 = <h2,T> = <h2, T - Pi T> <= |h2| (sqrt 3 / 2) |x2| |B|.

For x1 take g = x1. As h1 is symmetric with trace 0, |x1|^2 = <h1,T> = <h1,W>, where W is the symmetric part of Pi T without its trace. Let T'(a,b) = T(b,a), and let m = sum_a <g,a> B(a) be the trace of T. Then <T,T'> = |m|^2, and

    <T,T'_q> = < sum_b <g,bq> B(b), sum_a <g,a> B(aq) > = -| sum_a <g,a> B(aq) |^2 <= 0.

So <T, Pi T'> <= |m|^2/4. The symmetric part S of Pi T has |S|^2 = (<T,Pi T> + <T,Pi T'>)/2 <= (|T|^2 + |m|^2)/8 and trace m. Taking the trace away, |W|^2 = |S|^2 - |m|^2/(4n). As |m| <= |T| and n >= 2, this is at most (1/4 - 1/(4n)) |T|^2. []

The integrand in (1), divided by |B|^(s-2), is

    |B|^2 (6(n+1)|h1|^2 + 2(n-1)|h2|^2) + s < 6(n+1)x1 + 2(n-1)x2, x1 + x2 >.

By Lemma 3 it is at least

    6(n+1) (4n/(n-1) + s) |x1|^2 + 2(n-1) (4/3 + s) |x2|^2 + (8n+4) s <x1,x2>.

This form is positive definite if (8n+4)^2 s^2 < 48 (n^2-1) (4n/(n-1) + s) (4/3 + s). The difference of the two sides is 16 times the difference of the two sides of (*). As the inequality is strict, a small multiple of |B|^2 |h|^2 can be kept. []

### 1.5 The Cayley plane

Let G = F_4(-20) and let Gamma be a torsion-free cocompact lattice in it. The Proposition holds with r*(F) in the place of r*(n), that is, for 9 s^2 - 120 s - 128 < 0.

1.1 and 1.2 use of the group only this: property (T) of Gamma, a compact fundamental domain, G unimodular, averages over functions that are bi-invariant under K commute, and K g K = K g^-1 K. All of it holds here.

The tangent space is R^16. Let S_1,...,S_9 be the symmetric involutions that define Spin(9): they anticommute. The 36 products J = S_i S_j with i < j are skew, JJ = -1, and they span so(9), the holonomy algebra. Now A is

    A(a,b) = 2 h(a,b) + 1/4 sum_J h(Ja,Jb).

*The divergence is 0.* The curvature operator on Lambda^2 R^16 is a multiple of the projection to so(9). Its trace is half the scalar curvature, 16*36/2 = 288 = 8*36. So 1/2 sum_a R(a,Ja) = 8J for each J, and as in 1.3 the divergence of h(Ja,Jb) is 8B(b). The Ricci curvature is -36. Together: 2*(-36) + 1/4 * 36 * 8 = 0.

*The two parts.* Let h1 be the part of h in the span of the S_k and h2 the rest. S_i S_j commutes with S_k if k is not i or j, and anticommutes with it otherwise. So sum_J h(Ja,Jb) is 28 - 8 = 20 times h on the span of the S_k. The other symmetric matrices with trace 0 are spanned by the products of four different S_k. There 6 + 10 of the J commute and 20 anticommute, so the factor is -4. Hence A = 7 h1 + h2.

*The two bounds.* For real h and v in R^16

    |h1 v|^2 = |h1|^2 |v|^2 / 16,    |h2 v|^2 <= 7/8 |h2|^2 |v|^2.

The first holds because (sum t_k S_k)^2 = |t|^2. For the second let v and w be unit vectors and c = <v,w>. Then <h2 v, w> = <h2, W>, where W is the symmetric part of the matrix v w^T without its parts along the identity and along the S_k. So

    |W|^2 = (1 + c^2)/2 - c^2/16 - 1/16 sum_k <S_k v,w>^2.

Spin(9) is transitive on the unit sphere, so the S_k can be chosen with S_9 v = v. Then sum_k <S_k v,w>^2 >= <S_9 v,w>^2 = c^2, and |W|^2 <= 1/2 + 3c^2/8 <= 7/8.

*The inequality.* For B with values in H write h and B in an orthonormal basis of H. By the triangle inequality and Cauchy-Schwarz, |x1|^2 <= |h1|^2 |B|^2 / 16 and |x2|^2 <= 7/8 |h2|^2 |B|^2. So the integrand in (1), divided by |B|^(s-2), is at least

    7 (16 + s) |x1|^2 + (8/7 + s) |x2|^2 + 8 s <x1,x2>.

This is positive definite if 64 s^2 < 28 (16 + s)(8/7 + s), that is, 9 s^2 - 120 s - 128 < 0, or s < (20 + 4 sqrt 33)/3. The last part of 1.3 is the same with 36 in the place of 4n+8. []

### 1.6 The inequality at one point is sharp

**Proposition.** Lemma 2 is false for every s > 0 that violates (*), and the inequality in 1.5 for every s > 0 with 9 s^2 - 120 s - 128 >= 0. So a larger range of r needs more than this combination, this weight and Lap u = 0 at one point.

*Proof.* Let B(b) = <v,b> e with a unit vector e of H, and g = v. Then T is symmetric, |m| = |T| and all <T,T'_q> are 0, so both parts of Lemma 3 are equalities for h1 = W and h2 = T - Pi T. Both have trace 0 and are symmetric, and their signs are free. With opposite signs <x1,x2> = -|x1||x2|. So the form has a direction in which it is not positive if (*) fails. For the Cayley plane take the two parts of v v^T: both bounds in 1.5 are equalities, x1 and x2 are multiples of v, and the signs are free. []

The function exp(-(4n+2)t) in horospherical coordinates also has equality in both parts of Lemma 3, but with x1 and x2 in the same direction. There the mixed term helps.

## Step 2. From all isometric actions to measure preserving ones (Marrakchi-de la Salle, Theorem 4.3)
Let G be a topological group, 0 < p < q < infinity, and let G act continuously by affine isometries on an L^p space, c(g) = g.0. Then there are
a continuous measure preserving action of G on a space (Y,nu) and a cocycle b of G in L^q(Y,nu) for its linear action, with |b(g)|_q^q = |c(g)|_p^p for all g.
I have read the proof (Proposition 4.1, Lemma 4.2, Theorem 4.3); in short: by Banach-Lamperti one may assume that the linear part is
(dg mu/d mu)^{1/p} times a nonsingular change of variables of a space (Z,mu). On its Maharam extension Z x R_+ the functions
lambda^{-1/p} c(g) form a cocycle with values in C, and Y is the skew product Z x R_+ x C. With a radial Lipschitz function phi of compact support on C, b(g) is
the difference of h(z,lambda,w) = phi(w) and its translate, and the integral of |phi(w + lambda^{-1/p}a) - phi(w)|^q over lambda and w is a finite constant times |a|^p.
It is finite exactly because q > p. For q = p the question is open there (Question 4.5), and we don't use it. Y is standard and sigma-finite, being the product of Z, R_+ and C.

## Step 3. The Theorem
For p <= 2 it is property (T) (Bader-Furman-Gelander-Monod). Let 2 < p < r* and suppose that G acts on L^p without a fixed point. Then the orbit of 0 is unbounded (for 1 <= p < infinity a bounded orbit gives a
fixed point; quoted there from Bader-Furman-Gelander-Monod). Let Gamma_0 be a torsion-free cocompact lattice in G (Borel, Selberg). G = C Gamma_0 with C compact, so
the orbit of 0 under Gamma_0 is unbounded too. Choose q with p < q < r*. Step 2, for the group Gamma_0, gives a cocycle b in L^q(Y,nu), Y measure preserving, with |b(g)|_q unbounded. By Step 1 b(g) = gv - v,
so |b(g)|_q <= 2|v|_q. Contradiction. For any lattice Gamma in G: p_Gamma = p_G by their Theorem 8.6. []

## What is from others

- The combination A for s = 0: K. Corlette (1992), N. Mok, Y.-T. Siu and S.-K. Yeung (1993), N. Mok (1995), P. Pansu (1998).
- Property (T) for L^p and the use of Mazur's maps in 1.1: U. Bader, A. Furman, T. Gelander, N. Monod (2007).
- The contraction in 1.2: C. Druţu and P. Nowak, J. reine angew. Math. 754 (2019), 49-86, Theorems 1.1 and 3.4. A spectral gap on a uniformly convex family of representations gives a Markov operator of norm < 1 on the part without invariant vectors.
- The harmonic function in 1.2: K. Boucher and G. Grützner, arXiv:2601.06322, Propositions 3.6 and 3.8. For a semisimple group and an isometric representation with a spectral gap on a uniformly convex space they take a density that is invariant under K from both sides, and get a harmonic equivariant function on G/K from its fixed point. 1.2 does this for a cocompact lattice, written out with Clarkson's inequality.
- Weights |du|^s in such formulas: K. Uhlenbeck (1977). A parallel tensor together with such a weight: C. Blacker and S. Seto, Proc. Amer. Math. Soc. 147 (2019), 2197-2206, arXiv:1804.10876, section 3, for functions on Kaehler manifolds, with the complex structure as the tensor and with the Ricci term.
- Step 2: A. Marrakchi and M. de la Salle.

## The older proof of Step 1
"Part B", B.0 to B.3, (B1) and (B2) are the sections and formulas in the proof of `quaternionic-lattices-have-fixed-points-on-l-r-beyond-four`. This proof also covers measurable fields of Hilbert spaces.

Let N be the symmetric space of G, normalised to -4 <= K <= -1, and Ghat = G/centre (PSp(n,1), or F_4(-20), whose centre is trivial). Gamma_0 is a torsion-free cocompact lattice in Ghat, acting on a sigma-finite standard measure space (Y,nu)
and preserving nu. H is an equivariant measurable field of Hilbert spaces over Y (for the Theorem: H = C, trivial).
**Proposition.** For 2 <= r < r* every 1-cocycle b of Gamma_0 in L^r(Y;H) is b(g) = gv - v.
*Proof.* This is Part B of `quaternionic-lattices-have-fixed-points-on-l-r-beyond-four` with three changes: (a) the full range of r, (b) invariant sets of finite measure, (c) F_4(-20). Part B is stated for Sp(n,1) and r <= 4.4, because `quaternionic-lattices-have-fixed-points-on-l-r-beyond-four` needs no more.

(a) *All r < r*(n).* B.3 needs only the strict inequality 12(n^2-1)(4n/(n-1) + s)(4/3 + s) > s^2 (4n+2)^2 for s = r-2. Right side minus left side is 4 times
  (n+2)^2 s^2 - 4(4n-1)(n+1) s - 16 n(n+1),
because (4n+2)^2 - 12(n^2-1) = 4(n+2)^2. This polynomial has one positive root. A quarter of its discriminant is 4(4n-1)^2(n+1)^2 + 16n(n+1)(n+2)^2 = 4(n+1)(2n+1)^2(5n+1). So the root is
r*(n) - 2, and the inequality holds for 0 <= s < r*(n) - 2. [For the last line of the table: at s = 8 + 4 sqrt 5, where s^2 = 16s + 16, the polynomial is n(4s^2 - 12s - 16) + 4s^2 + 4s > 0.]

(b) *Invariant sets of finite measure.* Part B excludes them, only to have no invariant vectors in L^2 (B.0, B.1). Theorem 4.3 below doesn't exclude them, so they have to be dealt with.
Let T be the average of the translations by a finite symmetric generating set of Gamma_0 and the identity. By property (T), T^k converges in norm on L^2(Y;H), exponentially fast, to the
orthogonal projection E onto the invariant vectors. T is a contraction on L^infinity, hence so is E on the intersection of L^2 and L^infinity (take a limit almost everywhere). By interpolation T^k -> E in norm
on L^r, 2 <= r < infinity, where E is again the projection onto the invariant vectors along a Gamma_0-invariant complement, |E| <= 1. The cocycle Eb has values in invariant vectors,
so it is a homomorphism from Gamma_0 to a vector space, hence 0, as Gamma_0 has finite abelianisation. So b = (1-E)b.
In B.1 let P_t act on equivariant maps N -> (1-E)L^r(Y;H). E commutes with P_t, because E acts in Y and P_t in N. P_t(1-E) has norm at most 2 on L^infinity. On L^2 it decays exponentially, because the unitary
representation of Ghat induced from (1-E)L^2(Y;H) has no invariant vector. So it decays exponentially on L^r. As b, and so dV_0 and Delta V_0, have values in (1-E)L^r, the integral that defines sigma
converges. The rest of B.1, B.2 and B.3 uses nothing about invariant vectors.

(c) *F_4(-20).* d = 16, and the holonomy group is Spin(9). Let S_1,...,S_9 be the symmetric anticommuting involutions of R^16 that define it. For a unit vector v the projection to the octonionic line of v is
P_v = (1 + sum_i <S_i v,v> S_i)/2. The curvature tensor is -(I + S), where S is the tensor with the symmetries of a curvature tensor and S(u,v,v,u) = 3(|P_v u|^2 - <u,v>^2). [So K = -4 on planes in an
octonionic line and -1 on planes orthogonal to it.] Put Q = (-7 I + S)/4.
 - *Q sees no curvature.* Lambda^2 R^16 = so(9) + (an irreducible space of dimension 84). The curvature operator lives on the holonomy algebra so(9), so S = -1 on the second space. The trace of S on Lambda^2 is half
   the sum of S_ijji, (1/2) 16 * 3 * 7 = 168, so S = (168 + 84)/36 = 7 on so(9). Hence Q = 0 on so(9), the product of the operators Q and R is 0, and Q^{ijkl}R_{ijkm} = 0.
 - *Eigenvalues.* On symmetric matrices S acts by h -> 3(P(h) - h) with P(vv^T) = P_v, that is, P(h) = (tr h + sum_i tr(S_i h) S_i)/2. So P = 8 on the span of the S_i (h1) and P = 0 on the other trace-free
   matrices (h2). I acts by -1 on both. So L1 = (7 + 21)/4 = 7 and L2 = (7 - 3)/4 = 1.
 - *(B1).* For unit vectors u, v let u.v be the symmetrised product without trace. The pairs (|pi_1(u.v)|^2, |pi_2(u.v)|^2) are (1/16, 7/8) for u = v, (0, 1/2) for u orthogonal to v in its octonionic line, (1/16, 7/16) for u orthogonal
   to that line. [pi_1 = P/8 without trace. For the last two: |pi_1(u.v)|^2 = (1/16) sum_i <S_i u,v>^2, and those S_i v that are orthogonal to v form an orthonormal basis of the complement of the line, if S_9 is chosen with S_9 v = v.]
   So |h1 v|^2 <= |h1|^2/16 and |h2 v|^2 <= (7/8)|h2|^2.
 - *The condition of B.3* becomes 4*7*(16 + s)(8/7 + s) > 64 s^2, that is, 9s^2 - 120 s - 128 < 0, or s < (20 + 4 sqrt 33)/3 = r*(F) - 2.
 - Spin(9) fixes no vector of R^16 except 0, F_4(-20) has property (T), and B.1 holds for every such N.
 - *Test for Sp(n,1), from a reader.* u = exp(-(4n+2)t): both sides are 12(n^2-1)(2n+1)(r-1)|u'|^r, with h1 v = -(n-1)v, h2 v = -3(n+1)v, |h1|^2 = 4n(n-1), |h2|^2 = 12(n+1)^2.
 - *Test.* u = exp(-22t) in horospherical coordinates is harmonic. Both sides of the pointwise identity behind (B2) are 616(r-1)|u'|^r: on the left from div, on the right from h1 v = -v, h2 v = -21 v,
   |h1|^2 = 16, |h2|^2 = 504 (in units of |u'|).
The fixed vector v = V(y) is in L^r: V_0(y) is a finite sum of the b(g), and sigma(y) is in L^r(Y;H) for almost every y. []

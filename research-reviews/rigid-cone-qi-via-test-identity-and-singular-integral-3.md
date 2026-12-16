VERDICT: correct
REVIEWER: ref-rigid-2
PROVER: ga-recognize

Scope: the lemma on cocycles, Sections 6 and 7 of the route, the corollaries. The reviewer is an AI. The changes that the final report asks for were made after it, in the words it gives or nearly so; the changed sentences were not read again.

# Final report, on the text as it stands

VERDICT: correct (lemma, Sections 6 and 7, Corollaries 1 and 2 as they stand now; Section 6 rests on Proposition 3, which I did not referee). The paragraph "What was known about such families" must change, see 2.

**1. Changed places.** Lemma: (*), log k, the left-action form of q, real parts, open mapping theorem, credits, "we guess": all fine. Section 6, Corollary 1 with (A)+(B), "first average is enough", t real and not 0: correct.
*Proof for unipotent matrices, n >= 4: correct.* [v,E_(k,k+1)] = a_(k-1)E_(k-1,k+1) - a_(k+1)E_(k,k+2). For 1 < i < n-1 the two brackets have disjoint supports and contain -a_i E_(i-1,i+1) and a_i E_(i,i+2). Otherwise v = a_1 E_12 + a_(n-1)E_(n-1,n), and [v,E_23], [v,E_24] contain a_1 E_13, a_1 E_14. The case a_1 = 0 is the mirror image. Class n-1 <= 5 for n <= 6: right.
Sources seen (HTML through a page tool): KMX 2201.01648 Thm 1.3, KMX 2004.09271 Thm 1.9, Conj 1.11, Thm 1.12, Mukherjee-Samanta-Thandar Prop 5.9 and Cor 6.4, Amann Thm 3.1: used correctly.

**2. The cohomology ring separates a full 32-parameter family.** My first report found 11 parameters with products of degree 1 only and called the 32 parameters possibly new. That was too favourable. With H^2 one gets more.
*Statement.* If w has e3*∧e4*-coefficient not 0 and H*(c_w') is isomorphic to H*(c_w) as a graded real algebra, then c_w' is isomorphic to c_w.
Notation: numbers are the e_i* with i <= 10, X = 10, e_j the dual vectors of V_2; S = span of the six forms; a, b, c = the forms of e12, e13, e14 modulo 1; V' = V_1*/<1>; N = <a,b,c>; E' = <2,5,6>; M = Λ^3V'/(V'∧N).
(i) An isomorphism psi is a scalar k on H^1 (it preserves S; Example 3.4 is ultrarigid). The kernel of Λ^3H^1 -> H^3 is V_1*∧S + R(1∧w). So the image of Λ^3H^1 maps to M, for every w, compatibly with psi.
(ii) The classes τ = [2e11], θ5 = [5e11+2e15], θ6 = [6e11+2e16] in H^2 satisfy 1·τ = 2∧w, 1·θ5 = 2(5∧w), 1·θ6 = 2(6∧w) (use d(e11e15), d(e11e16) and d(l∧e17), l = 2,5,6), and 2·τ = 0.
(iii) H^2(c_w) = Λ^2V_1*/S + (the forms Σ l_j e_j with Σ l_j∧ω_j = 0, ω_j the form of e_j, modulo 1e11), as 1∧w is not in V_1*∧S. If 1·η lies in the image of Λ^3H^1, then η is in Λ^2V_1*/S + <1e15, 1e16, τ, θ5, θ6>. If 2·η does too, θ5 and θ6 drop out.
(iv) Apply this to psi(τ'), psi(θ5'), psi(θ6'). In M: 2∧w' = t(2∧w), and 5∧w', 6∧w' are in E'∧w.
(v) a, b, c have no linear syzygy modulo <1,2>. So w' = tw + n + 2∧l modulo 1, n in N.
(vi) So (e-t5)∧w is in V'∧N + 2∧5∧V' for some e in E'. Compare the terms with exactly one factor from E'. On the right the P-parts (P: 3,4,7,8,9,X) lie in N_P + m∧3, N_P + l∧(3+4-8), N_P - l∧8 + m∧(3+4-9), with l in <7,8,9,X>, m in <7+X,9>. None contains 3∧4. So e = t5, then 5∧2∧l is in V'∧N, and l is in <2,5>. In the same way l is in <2,6>. So 2∧l = 0 and w' is in tw + B. If t = 0, the kernels in (i) have different dimensions. QED
The w with 3∧4-coefficient 1, modulo B, form an affine space of dimension 32. By Gotfredsen and Kyed no two of these groups are quasi-isometric. So the literal statement of Corollary 2 follows from an earlier theorem and this computation. For the other w (coefficient 0) I decided nothing. The computation is mine alone and by hand; somebody else should check (iii)-(vi).

**3. New sentences.**
- Replace from "By a hand computation of two of our referees" to the end of that paragraph by: "By a hand computation of a referee it determines `c_w` up to isomorphism whenever the coefficient of `e3*∧e4*` in `w` is not 0. These `w` already form a family with 32 parameters. So the statement of Corollary 2 also follows from the theorem of Gotfredsen and Kyed and that computation. We do not know whether the ring separates the other `c_w`. Our theorem treats all pairs at once, and no invariant has to be computed."
- Setting of the example after the theorem: "if `C` has class 2 and `v`, not 0, is in `V_1`". For the map z exp(y(z)) add "(here s >= 2, by (B))"; for s = 1 it can fail.
- Last sentence of "What is open": Theorem 1.12 is local and holds after a graded automorphism from a finite set. Replace "show that quasiconformal maps preserve a foliation (...), so that a slow and a fast direction exist" by "show that quasiconformal maps, after composition with one of finitely many graded automorphisms, locally preserve the foliation by cosets of a proper subgroup (Theorem 1.12 in https://arxiv.org/abs/2004.09271)".

# First report, before the repairs

VERDICT: correct (for the assigned parts: lift-claim.md, lift-route.md, Sections 6 and 7 of rigid-route.md, Corollaries 1 and 2). One comparison with earlier results in Corollary 2 has to be changed, see B1.

Scope. I did not referee Sections 1-5 of rigid-route.md. Section 6 and both corollaries use
Proposition 3 of Section 5 as a black box, so they are correct only if that is. Everything below was
derived by hand; nothing was run.

## A. What I checked

### A1. The lifting lemma (Text 1)

*Gauge change.* c'(o,g)c'(og,h) = exp(x(o)) c(o,g) exp(-x(og)) exp(x(og)) c(og,h) exp(-x(ogh)) = c'(o,gh).
First layer: x(o) + L(g) + x(og) - x(o) - x(og) = L(g). Correct. Continuity into L^p: the
coordinates of log c' are polynomials in functions that depend continuously on g in every L^p
(Hoelder), and G acts strongly continuously on L^p for p finite. This is where "every finite p" is used.

*Formula (1) of the route.* s(gh)n(o,gh) = s(g)n(o,g)s(h)n(og,h) = s(gh)k(g,h) n(o,g)^(s(h)) n(og,h).
Correct, with y^h = h^-1 y h, so the inverse r(h)^-1 is on the right factor.

*First average.* N acts trivially on U = n/[n,n], so r(g) = Ad(exp L(g)) is an action of G. The
condition for g -> s(g)exp(m(g)) to be a homomorphism into H/N_2 is
m(gh) = k'(g,h) + r(h)^-1 m(g) + m(h). This is what integration gives. Correct.

*Second layer.* a = n' - m, so (2) and mean 0 are right. I multiplied out
s_1(g)exp(~a+b)(o,g) s_1(h)exp(~a+b)(og,h) and get the stated formula for b, including the order in
the term [r(h)^-1 a(o,g), a(og,h)]/2. It uses [n,n_2] = 0 three times: k_1 is central in N, N acts
trivially on n_2 (so r_2 is an action of G), and BCH stops after the first bracket. t_h is linear,
so its term has mean 0. (3) is right. B' = B - p/2 satisfies the homomorphism equation, and
phi(g)phi(h) = s_1(gh)exp(k_1 + r_2(h)^-1 B'(g) + B'(h)) = phi(gh). Correct.

*Lemma 2 implies Lemma 1.* a_i satisfies (2). I recomputed
q_i(g,h) = P_i(h) - P_i(gh) + r_2(h)^-1 P_i(g): the first term uses invariance of mu, the second
a(og,h) = a(o,gh) - r(h)^-1 a(o,g) and r(gh)^-1 = r(h)^-1 r(g)^-1. Correct, p = -P_i is continuous, and
|q_i - q| <= C ||a_i(.,g)-a(.,g)||_2 ||a(.,h)||_2 gives uniform convergence on compact sets.

*Coboundaries are closed.* With q~(g,h) = r_2(gh)q(g,h) and p~(g) = r_2(g)p(g) the convention becomes the
usual one for left modules, q~ = -(delta p~). So van Est applies. H^2(G,n_2) = H^2(g,n_2) is finite
dimensional. A continuous linear map between Frechet spaces with image of finite codimension has
closed image (add a finite-dimensional complement, open mapping theorem). The limit q is a cocycle,
since each q_i is. Correct. C(G,n_2) is Frechet because G is sigma-compact.

*The claim on unitary representations.* b(gz) = b(zg) gives (1-pi(z))b(g) = (1-pi(g))b(z). J commutes
with G and is invertible on Q_i'W' since |1-nu^| is bounded below there (absolutely continuous nu:
|nu^| < 1 off 0; Riemann-Lebesgue at infinity). On W^Z, b(z) is G-invariant, so 0, and b descends to
G/Z, which has no invariant vectors in W^Z. The centre is R^d with d >= 1, so the induction works;
it starts at dim G = 0, where W = 0. E({0}) = 0 on W', so Q_i' -> 1. Correct.

*Unipotent coefficients.* A(g) = r(g)a(.,g) satisfies A(gh) = A(g) + (pi(g) ⊗ r(g))A(h). Correct.
H^1(G,Q_iW) = 0 passes through the filtration. Q_iA(g) = (pi⊗r)(g)z_i - z_i is the stated formula for
a_i after applying r(g)^-1. The convergence is uniform on compact sets, because the image of a
compact set is compact and the Q_i are contractions. Correct.

*Isomorphism.* L onto gives phi(G)[H,H] = H, so phi is onto. Equal dimensions: discrete kernel, so a
covering of a simply connected group. Correct.

*Condition on N.* [N,N] is in the 4th and [N,[N,N]] in the 6th term of the lower central series.
Correct. Metabelian means N abelian. Correct.

### A2. Section 6 of the route

o(gh) = o(g)(og)(h). The action is a right action and f_z g = f_(zg). O is compact and metrizable, G is
amenable, so there is an ergodic invariant probability measure. (o,g) -> o(g) is continuous on O x G,
so g -> log c(.,g) is continuous even in the sup norm. Proposition 3 gives hypothesis (1) with
L(g) = g_1 and x in every L^p; ergodicity is needed only in the lemma. L is onto and
dim G = dim C = dim H. Correct.

### A3. (B) for ultrarigid cones, and Corollary 1

If v is not central, [v,V_1] is not 0, so rank 1 is used up on V_1 and ad v = 0 on V_2, V_3, ... The map
D(x) = xi(x)v is a derivation: on V_1 x V_1 the two terms xi(x)xi(y)a cancel, on V_1 x V_i (i >= 2) all
terms are 0. D has rank 1 on V_1, so it is independent of the derivation of the dilations. The
derivations of degree 0 are the solutions of real linear equations, so the real dimension is >= 2.
Correct. (It also follows from Lemma 5.6 of 1104.3071 with the theorem of Ottazzi and Warhurst.)
Corollary 1 follows as said; the class of the group, of its completion and of the cone agree.

### A4. The 17-dimensional family

Forms of the bracket, from Example 3.4 and 3.5 (ij = ei*∧ej*, X = 10):
- e11: 12. e15: 15. e16: 16.
- e12: a = 25+35+45+58+68+79-9X.
- e13: 13 + b, b = 23+36+46+56+69+7X+89.
- e14: 14 + c, c = 26+37+48+59+6X+78+8X.
- e17: only [e1,e11].

*Jacobi.* For x,y,z in V_1 the cyclic sum of [x,[y,z]] is (e1*∧e1*∧e2*)(x,y,z)e17 = 0. All other triples
give 0 by degree. The term w(x,y)e17 is central and does not enter double brackets. So c and all c_w
are Lie algebras. *Cone.* [e1,[e1,e2]_w] = e17, so the second term of the lower central series of c_w is
V_2+V_3 and the third is V_3. The graded algebra is c. Correct.

*Isomorphisms.* The induced graded automorphism is a dilation by t, not 0. Comparison of e17 gives the
displayed equation, so w' = t w + (element of B). Conversely every t, alpha, gamma gives an
isomorphism, as [V_2,V_2] = 0. [alpha(x),y]+[x,alpha(y)] = (e1*∧l)(x,y) with l = the e11-coordinate of
alpha, arbitrary. Correct.

*Dimension.* 9 for e1*∧V_1*. The forms for e12, e13, e14 are independent modulo it: 25 occurs only in e12,
23 only in e13, 37 only in e14. So dim B = 12 and 45 - 12 = 33. Classes: one point and the points
of a real projective space of dimension 32. Correct.

*Ultrarigidity.* The source only says "verified with a MAPLE package". I checked it by hand. Let A in
GL(V_1*) preserve the span S of the six forms.
1. If a square-zero form in S has the part xa+yb+zc modulo e1*, the coefficients at 2579, 2389, 2367
   give x = 0, y = 0, z = 0. So the decomposable forms in S are e1*∧<2,5,6>. Hence A preserves <1> and
   <1,2,5,6>.
2. On P = {e1=e2=e5=e6=0} the Pfaffian of xa+yb+zc is ±x z^2. So A preserves <a,b>, <b,c>, <b>. In
   <a,b> only multiples of a have rank 2 on P, so also <a>.
3. Modulo 1: a = (2+3+4-8)∧5 + 6∧8 + (7+X)∧9 and b = 2∧3 + (3+4+5-9)∧6 + 7∧X + 8∧9. The kernel of b is
   f4-f5; contraction of c and a with it gives the invariant lines <8-9> and <2+3+4+5-8>. With the
   supports of a and b and the two dual brackets, the lines <6>, <5>, <2>, <6+7+X> are invariant
   too. If 6 -> k6 and 8-9 -> k'(8-9), then 8 -> k'8+(k'-k)(6+7+X) and 9 -> k'9+(k'-k)(6+7+X).
4. Now use c -> (multiple of c) + sb. The coefficient of 3∧9 gives k' = k, that of (3+4)∧8 gives
   2 -> k2, those of 2∧7, 2∧(7+X), 3∧(7+X) fix the images of 3 and 7. So A = k modulo 1, and s = 0.
5. Write A(i) = k i + l_i 1 for i >= 2 and A(1) = l 1. The conditions for a, b+13, c+14 modulo
   <2,5,6> give all l_i = 0 and l = k.
So the graded automorphisms of Example 3.4 are the dilations, and so are those of Example 3.5
(divide by V_3). The table as printed is fine, and the family does not depend on MAPLE.

## B. Sentences in the claims that are false, too strong or misleading

**B1. (rigid-claim, Corollary 2; must be changed.)** "Betti numbers cannot separate infinitely many of
them" is true, but it hides that a stronger known invariant does. The real cohomology ring is a
quasi-isometry invariant (Sauer for finitely generated groups, Gotfredsen and Kyed for all simply
connected nilpotent Lie groups), and it separates infinitely many c_w:
- The kernel of Λ^2 H^1 -> H^2 of c_w is S. By A4 a ring isomorphism acts on H^1 = V_1* by a scalar.
- The kernel of Λ^3 H^1 -> H^3 is V_1*∧S + R(e1*∧w). (d(e1*∧e17*) = e1*∧w up to sign; a count by weight
  shows that there is nothing else.) So the ring determines e1*∧w modulo V_1*∧S, up to a factor.
- a, b, c have no linear relation l∧a+m∧b+n∧c = 0 modulo e1* with l, m, n not all 0 (compared
  coefficients). So e1*∧w is in V_1*∧S only for w in W_0 = e1*∧V_1* + V_1*∧<e2*,e5*,e6*> + <a,b,c>, and
  Λ^2V_1*/W_0 has dimension 15 - 3 = 12.
So the ring already gives a family with 11 parameters, for example w = e3*∧e4* + s e3*∧e8*. For rational
s these groups have lattices, so Sauer's theorem of 2004/2006 is enough. What is new in Corollary 2
is at most: *all* 32 parameters, that is, all pairs. I did not decide whether the rest of the ring
separates the remaining 21 directions in W_0/B. The text should say this in place of the
sentence on Betti numbers.

**B2. (lift-claim, "Use".)** "They get the real cohomology ring": Shalom gets the Betti numbers, Sauer the
ring.

**B3. (rigid-claim, definition of ultrarigid.)** Say that t is any real number other than 0. With t > 0 only,
no Carnot group is ultrarigid (t = -1 is always an automorphism). The source and Section 7 use t not 0.

**B4. (lift-route, Section 5.)** "If the growth of a(.,g) is slower than the square root of |g|, the product
does tend to 0" is stated without proof. Mark it as a guess or remove it. Nothing depends on it.

## C. Small gaps, each filled here

- Lemma 2 uses a spectral measure, so complex scalars, but z_i should be real. Take real parts of z_i:
  a and r are real.
- "van Est" is quoted for the convention with r_2(h)^-1 on the first argument. Add the
  substitution q~(g,h) = r_2(gh)q(g,h).
- "So the image is closed": add "by the open mapping theorem".
- "No invariant vectors since the action is ergodic": a function that is invariant almost everywhere
  for each g agrees almost everywhere with an invariant one (G is second countable). Standard.

## D. Missing credits

- The claim in the proof of Lemma 2 is the known vanishing of reduced 1-cohomology for nilpotent
  groups (Guichardet 1972; it is Shalom's property H_T). arXiv:1711.05566 credits Guichardet. I did not
  see the 1972 paper itself. The proof in the text is complete, so only the credit is missing.
- T. Gotfredsen, D. Kyed, Cohomological induction and uniform measure equivalence, Fund. Math. 255
  (2021), 19-49; G. Antonelli, R. Young, arXiv:2405.18598 (short proof by averages over G, close in
  method to Text 1).
- C. Llosa Isenrich, G. Pallier, R. Tessera, arXiv:2008.01211: groups with the same cone and different
  Dehn functions. It belongs in "Relation to earlier results", as does M. Amann, arXiv:1710.04542
  (non-isomorphic algebras with the same cone and the same cohomology ring; seen in a search
  summary only).

## E. Unclear places and a simplification

- lift-route uses the number (1) for its own formula and the target has another (1); Section 6 of the
  other route cites "(1)" of the target. Rename one.
- k, k_1 are group elements in s(g)s(h) = s(gh)k(g,h) and Lie algebra elements in (3). Say "log".
- Corollary 2 has class 3, so [H,H] is abelian and Sections 3 and 4 of lift-route are not needed for it.
  Worth one sentence: the first average is enough there.

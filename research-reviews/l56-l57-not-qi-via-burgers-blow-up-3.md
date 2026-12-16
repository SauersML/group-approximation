VERDICT: correct
REVIEWER: ga-qi-referee-3
PROVER: ga-recognize

Parts A and B are about the FIRST version of claim.md and route.md; the last section, "Final text", is about the revised one. The mathematics (theorem, route.md, corollary) is correct; I found no gap. The first version of claim.md was not ready as written: one sentence about the preprint arXiv:2611.12009 is not supported by its text and must be replaced (B5b), one overstates what that preprint announces (B5a), and three smaller wordings should change (B1, B6, A-idea).

# Part A. The proof

## A0. Own version, written before opening route.md
File: `ref3/own_argument.md` (my working notes, a sketch, not a full proof). Same skeleton (growth function of the a-coordinate, good scale, blow-up on the b,c-planes). It differs in two places, so it is a partial cross-check:
- I first show that the growth function cannot be below every small power, by integrating eps_H around a rectangle. The route avoids this by `M(T) = max(s(T), T^(1/2))`.
- My ending does not use Burgers' equation. In my notes it is only a sketch: it asserts, without proof, that the cone maps are affine (stronger than Lemma 1). The completed form is in "Final text" below. Outline: Z_T is constant on each T-line; U is sublinear in T, so that constant does not depend on X; hence U_T = 0; then W_XT = 0 gives U_X = 0. This agrees with the route: "U constant along the image of each t-line" is Burgers' equation read in the target coordinates (V,W).

## A1. Line-by-line check of route.md
**Section 1.** Structure equations, both left-translation formulas and (1) checked by hand; left invariance of the five forms and associativity also checked in exact rational arithmetic at 50 random points per group (`ref3/num.py`). (2) holds; for H only the bounds on U, V, W are claimed, and only those are used. Smoothing: valid for H. It uses only that the k-th coordinate of m^-1 h is h_k - m_k plus a polynomial in earlier coordinates, equivariance, and a lattice in G. No dilation of H is used.

**Lemma 1.** (1) The formula for z b^-t a^sigma b^t and its analogues for c and d are right, the order b, c, d, e is right, and each step uses only invariance already proved. (2) Right. (3) Right: K(y)K(y')^-1 lies in A because both have the same U; the error is O(sigma^2) because W has weight 2; dropping the summand tb is allowed by (2). The sign argument is complete, since v_z(1) is continuous in z and never 0.

**Lemma 2.** True for H. The extra term of the group law has weight 3 in a coordinate of weight 4, so the rescaled laws converge to that of G. S_r is used on H only as a coordinate map, and the route says so. The base points z_k are arbitrary, so all later uses are uniform in the base point. Optional: add one line saying that these coordinates differ from exponential ones by a polynomial map whose top-weight part is homogeneous, since Pansu's theorem is usually stated in exponential coordinates.

**Section 3.** (3), (E1), (E2), (E3), (4) checked, including the endpoint S = s(T). Increments of U_z are values of U_z' because b and c commute in G. The supremum in E(T,S) is over all z, so uniformity is built in. (5) checked in all three ranges of tau, including tau_0 -> infinity.

**Section 4.** (a) The box |t'| <= R, |x'| <= R^2 lies in the box of E(RT_k, eRS_k), and the small box likewise; equicontinuity is therefore proved in the c-direction too, not only along b. (b) Right. (c) Right: the product U(g_1)(V(g_2)-V(g_1)) is O((S_k/T_k)^(1/2)) after rescaling, and Lemma 2 is applied at scale (T_k S_k)^(1/2) with moving base points, which is allowed. Psi is a homeomorphism of the plane.

**Section 5.** Every power of T_k, S_k in (9) checked. The signs in dq_k, du_k^q_k, dA_2 and in both Stokes formulas are right. The degree n cancels in (11).

**kappa.** kappa_k = (T_k^2 S_k)/(T_k S_k^3) = T_k/S_k^2, positive, and at most 1 because S_k >= T_k^(1/2). In distribution form (11) is (g^2/2)_V + (g^3/3)_W = -kappa: loss, as stated. For a target G the term dV^p is absent and the right side is 0; this is the only place where the bracket [b,c] = e enters.

**Lemma 3.** Right, both one-sided computations and the extension to whole lines.

**Section 7, both cases.** kappa > 0 contradicts (11) once g is constant. kappa = 0 forces S_k = s(T_k) for large k, so (6) holds and u is not constant. The case S_k = T_k^(1/2) > s(T_k) has kappa_k = 1 and falls under the first. Nothing is missing.

**Hidden use of G?** None found. The source must be G (b and c commute, A is abelian), the target must be H; a quasi-isometry can be inverted, so this is no restriction.

## A2. Wording of "Idea of the proof" in claim.md (not an error in the proof)
- The limit satisfies Burgers' equation as a function of the b- and c-coordinates of the IMAGE, not of the plane z<b,c> of G, as the text suggests.
- "forces it to lose energy at a constant rate" is the case kappa > 0 only. If the rate is 0, the contradiction is that the limit was chosen non-constant. Say both.

# Part B. The literature

**B1. Conjecture.** 19.114 in the survey is right. "Farb and Mosher": the survey says "first asked by Farb and Mosher", and arXiv:2008.01211 says "mentioned as an open question in [FM00]". CHANGE to "(asked by Farb and Mosher; Conjecture 19.114 in ...)".

**B2. Survey on the pair.** Correct: "they seem to be the smallest open case", Carn(L5,6) = L5,7, isomorphic graded cohomology algebras, not separated by Pansu, Shalom or Sauer. The title says "the smallest open pair" without "seems"; that is supported by arXiv:2008.01211, page 2: "The lowest-dimensional example of a pair ... for which Conjecture 1.1 is still open occurs in dimension 5".

**B3. Dehn functions.** Correct: Table 1 of arXiv:2008.01211 gives n^5 for both L5,7 and L5,6.

**B4. Corollary, pair by pair.**
- Different dimensions, and dimension at most 4: settled by dimension and growth degree (survey, Section 19.7).
- Dimension 5, growth degrees of L5,1..L5,9: 5, 6, 8, 6, 8, 11, 11, 7, 10 (recomputed). Remaining pairs: (2,4), (3,5), (6,7).
- (2,4): both Carnot and not isomorphic; Pansu.
- (3,5): Sauer's theorem is for groups with lattices. It applies: both algebras have rational structure constants, so both groups have lattices, quasi-isometric to the groups. The rank of S^2 H^2 -> H^4 is 1 for l5,3 and 2 for l5,5 (recomputed, `ref3/coh.py`). Gotfredsen and Kyed (arXiv:1904.03862) remove the lattice hypothesis.
- (6,7): the theorem.
The corollary is correct. Independent confirmation worth citing: Kivioja, Le Donne and Nicolussi Golo, arXiv:2104.00368, Section 5, find that A5,6 and A5,2 (these two groups) are the only pair of simply connected nilpotent groups left open in dimension 5.

**B5. Das, arXiv:2611.12009 (only v1 exists, 9 November 2026).**
- (a) "announces a proof of the whole conjecture" is too strong. Theorems 1.1 and 1.2 are about finitely generated torsion-free nilpotent groups, that is, Lie groups with lattices. CHANGE to "announces a proof of the conjecture for finitely generated torsion-free nilpotent groups".
- (b) "Its proof uses the statement that every distal system is equicontinuous (Remark 2.23), which is false." The statement is in Remark 2.23 and it is false. But the proof does NOT use it as far as the text shows: the remark is never cited, and the proof of Theorem 1.1 passes from the distal system to its maximal equicontinuous factor (Theorem 5.5), which would be pointless if the two notions agreed. As written the sentence is unfair. MUST CHANGE.
- (c) A step that the proof does use and that fails is Lemma 5.1 (page 19): the action of Gamma x Lambda on the one-point compactification of X is distal, "since" inf d(gx, infinity) > 0. X is non-compact, and an infinite group acting properly discontinuously moves x out of every compact set, so the infimum is 0. (The premise of the paper's proof, Gx = X, which I read as density of the orbit because the text extraction drops overlines, gives the same.) The proof of Theorem 1.1 (page 24) then applies Theorem 5.5 to this space as "minimal and distal"; it is not minimal either, because infinity is a fixed point.
- (d) The contradiction with Theorem 1.4 of arXiv:2505.17865 is real. That theorem covers "two virtually nilpotent finitely generated groups with isomorphic associated Carnot"; L^p orbit equivalence with p > 1 implies integrable measure equivalence; lattices in G and H have the same Carnot group and non-isomorphic Malcev completions. Both are preprints, so say that the two theorems cannot both hold.
- (e) Counterexample to Remark 2.23: T(x,y) = (x+alpha, y+x) on the 2-torus, alpha irrational. Distal: if x differs from x', the first coordinates keep their distance; if x = x', the second ones do. Not equicontinuous: T^n(x,y) = (x+n alpha, y+nx+n(n-1)alpha/2), so points with equal y and x-distance 1/(2n) reach distance 1/2 in the second coordinate.

Proposed text: "K. Das (arXiv:2611.12009v1, 9 November 2026) announces a proof of the conjecture for finitely generated torsion-free nilpotent groups. The main theorem there assumes only integrable measure equivalence. In that form it cannot hold together with Theorem 1.4 of Delabie, Llosa Isenrich and Tessera (arXiv:2505.17865), by which lattices in G and H are L^p orbit equivalent for some p > 1. Das's proof also uses Lemma 5.1, which says that the action on the one-point compactification of the non-compact coupling space is distal; this fails, because every orbit comes arbitrarily close to the added point."

**B6. Kyed and Petersen, arXiv:1503.04068.** Substance right. The arXiv comment reads: "v2: ... the result on quasi-isometry classification of csc nilpotent Lie groups removed due to a flaw in the proof". The paper itself was not withdrawn (Glasgow Math. J. 62 (2020), 706-736). CHANGE "was withdrawn by its authors in version 2" to "was removed by its authors in version 2 because of a flaw in the proof".

**B7. References in route.md.** Pansu 1983 and 1989: right. Xie, arXiv:1308.3027, "Quasiconformal maps on model Filiform groups": right. Dafermos: author, title and journal confirmed; volume and pages not confirmed by my search.

**B8. "We searched ... and found no earlier proof."** My searches agree.

## Searches (WebSearch, 2026-12-16)
1. quasi-isometric simply connected nilpotent Lie groups are isomorphic conjecture proof 2026 arXiv
2. Kajal Das "Integrable measure equivalence and Gromov's conjecture on nilpotent groups"
3. quasi-isometry classification five-dimensional nilpotent Lie groups L_{5,6} L_{5,7} filiform not quasi-isometric
4. quasi-isometry invariance adjoint cohomology simply connected nilpotent Lie group Cornulier smallest open case dimension 5
5. Zenodo quasi-isometric nilpotent Lie groups isomorphic proof preprint Malcev completion quasi-isometry invariant
6. quasi-isometries of nilpotent groups C-infinity algebra minimal model cohomology invariant quasi-isometry Antonelli Young higher Massey products 2026
7. "nilpotent" "quasi-isometric" Burgers equation asymptotic cone model filiform group quasi-isometries rigidity
8. Xie "quasiconformal maps on model filiform groups" arXiv 1308.3027
9. Dafermos "Continuous solutions for balance laws" Ricerche di Matematica 55 2006 79-91
10. papers citing "On the quasi-isometric classification of locally compact groups" nilpotent Lie groups quasi-isometry invariants 2026
11. site:zenodo.org nilpotent Lie groups quasi-isometric isomorphic Cornulier conjecture 19.114
12. nilpotent groups quasi-isometry (zenodo.org only)
13. papers citing "L^p measure equivalence of nilpotent groups" Delabie Llosa Isenrich Tessera quasi-isometry nilpotent Lie groups 2026
14. quasi-isometric rigidity of nilpotent Lie groups December 2026 arXiv non-Carnot nilpotent groups distinguished up to quasi-isometry same asymptotic cone same cohomology ring
15. "nilpotent" "not quasi-isometric" lattices same Carnot graded group new quasi-isometry invariant 2026 preprint Llosa Isenrich Pallier
16. Kyed Petersen "Quasi-isometries of nilpotent groups" arXiv 1503.04068 version 1 flaw in the proof removed
17. Gromov conjecture nilpotent groups quasi-isometric Malcev completions isomorphic counterexample or gap Das 2611.12009 comment
18. distal minimal not equicontinuous skew product torus nilflow Furstenberg structure of distal flows example
19. five-dimensional nilpotent Lie group quasi-isometric to its associated Carnot group standard filiform "A_{5,6}" "A_{5,2}" quasi-isometry resolved
20. quasi-isometry simply connected nilpotent Lie groups isomorphic theorem Pansu conjecture proof (zenodo.org only)
21. sublinear bilipschitz equivalence nilpotent groups lower bound exponent filiform group and its Carnot graded group Pallier 2026

Also two arXiv API listings, newest first (all:"quasi-isometric" AND all:nilpotent; all:"quasi-isometry" AND all:nilpotent). The Zenodo API refused the request (403), so Zenodo was covered only by searches 5, 11, 12 and 20; search 11 returned no Zenodo pages.

Found: no earlier proof of this case and no other claim of the whole conjecture. Closest recent papers:
- arXiv:2610.13055 (Mukherjee, Samanta, Thandar, 9 October 2026): multiplicative constants of quasi-isometries of one 7-dimensional group. Introduction read, rest searched for "conjecture", "filiform", "isomorphic" (no hits). Does not treat the pair.
- arXiv:2611.39122 (Burago, 28 November 2026): lattices in one 8-dimensional group, by a filtered cohomology ring. First half read, rest searched; does not treat the pair. By my hand computation the filtered cohomology rings of G and H are isomorphic, so this invariant does not separate them.
- arXiv:2310.11144v3 (25 September 2026) and arXiv:2410.05042v3 (15 February 2026) both still call the nilpotent conjecture open.

# Final text

Checked: `out/claim.md` (sha256 fbeecff1dfc76005...) and `out/route.md` (sha256 8d560682f3df74be...), against the first version and against the sources.

**The verdict stands: correct.** Two wordings in claim.md still have to change (F1, F2). Neither touches the theorem or its proof.

**F1. Title of claim.md: "simply connected" is missing.** "Quasi-isometric nilpotent Lie groups of dimension at most five are isomorphic" is false as it stands: the circle is quasi-isometric to the trivial group. The corollary in the text has the right hypothesis. For example: "The five-dimensional nilpotent groups l_{5,6} and l_{5,7} are not quasi-isometric, so quasi-isometric simply connected nilpotent Lie groups of dimension at most five are isomorphic".

**F2. Status paragraph: "Its proof also uses Lemma 5.1".** The sentence before ends with Theorem 1.4 of Delabie, Llosa Isenrich and Tessera, so "Its" can be read as their proof. Write "Das's proof also uses Lemma 5.1".

**Other new sentences of claim.md: right.**
- "asked by Farb and Mosher"; "The survey says that G and H seem to be the smallest open case".
- arXiv:2104.00368, Section 5: it names one pair, A5,6 and A5,2, whose quasi-isometry relation "remains open" among the simply connected Lie groups of polynomial growth of dimension 5. Its table identifies them with L5,6 and L5,7. The sentence in claim.md is exact for nilpotent groups.
- Corollary: dimension and growth degree, Pansu, Sauer. Sauer is needed only for l_{5,3} and l_{5,5}, and both groups have lattices.
- Idea of the proof: the variables are now those of the image, and both cases are named.
- Das: scope, the conflict with Theorem 1.4, and Lemma 5.1. Kyed and Petersen: matches the arXiv comment. The description of the searches is accurate.

**Changes in route.md: right.**
- Lemma 1(3), new path argument: correct, and simpler than the first one. The end point of the path is y exp(xc + (1/2)x sigma d + (1/6)x sigma^2 e) (also checked in exact arithmetic).
- Lemma 2, new direct proof: correct. The rescaled forms are right, including the factor 1/r in front of V dW for H; e^(n^4) is a fourfold commutator in H as well as in G (checked in exact arithmetic). The path of bounded length in the first half exists by the second half, which does not depend on the first.
- (E3), Section 4(c), Lemma 3 and the references: correct.

**The ending without Burgers' equation.** As written in my notes it is not complete. It becomes complete inside the route if Lemma 1(3) is strengthened to: W(F(y c^x)) - W(F(y)) = kappa_F x exactly, for a constant kappa_F. This follows from Xie's classification (arXiv:1308.3027, Theorem 1.1, for the model filiform groups of step at least 3): F is a composition of left translations, graded automorphisms and maps F_h, and each of these changes W linearly along c in a coset of A. Then:
1. Lemma 2 at the base points z_k b^(T_k t') and scale (T_k S_k)^(1/2) gives w(t',x') = w(t',0) + K(t') x' with K(t') not 0.
2. From dW_k = p_k + u_k dV_k in the direction t', w(t',x') - w(0,x') is the integral of u(.,x') dv from 0 to t'. Subtract the same for x' = 0: (K(t') - K(0)) x' is the integral of (u(.,x') - u(.,0)) dv.
3. By Section 4(a) the right side is O(|x'|^(1/2)) for fixed t'. So K is constant and the integral is 0 for all t', and u does not depend on x', because v is bilipschitz.
4. So g depends on V only, and (10) reduces to g_V = 0. Hence g is constant, and Section 7 ends the proof as before.
This replaces Lemma 3 only; (10) and (11) are still needed. Lemma 3 is elementary, so the route's own ending assumes less.

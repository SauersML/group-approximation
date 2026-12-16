VERDICT: correct
REVIEWER: ga-frobenius-ref-1
PROVER: ga-frobenius

Text reviewed (sha256, first 16 digits): claim 0baf1ff13678083e, proof 60a2435c1bf3fadc. The proof file is unchanged since my previous full reading;
I read the claim file completely again in this version. No correction is needed.

## 1. History of the verdict

First reading: correct, with corrections to the statement. Second reading: "gap", only because the claim cited arXiv:1809.09057 (a paper on mean field
games) for De Chiffre--Ozawa--Thom and described it as averaging over a multiplicity space. The current text cites arXiv:1706.04544 for passing
through a dilation to a representation on a larger space. That is the right number and fits the paper (Stinespring dilation in the proof of its
Theorem 3.1). The mathematics was never in question.

## 2. The proof, line by line

**Logic.** (b)=>(a): delta = min(delta_0, eps/C). (a)=>(c): eps = 1. (c)=>(d): H = C^k, W = 1. (d)=>(b) is the content. Lowering eta to at most 1
and raising K to at least 1 keeps (d) true.

**(1).** Average over U(N), then ||z (x) 1||_t = N^(1/t) ||z||_t. Right for 1 <= t < infinity.

**(2).** p >= 2: q = p/2, Hoelder. 1 < p < 2: q = 1, ||xy||_1 <= ||x||_2 ||y||_2 <= ||x||_p ||y||_p. In both cases q <= p, so
||E(xy)||_p <= ||E(xy)||_q <= N^(-1/q) ||xy||_q. The space in the middle may be infinite-dimensional; all operators used have rank at most kN.

**Amplification.** N >= 1 since delta <= eta; floor(x) >= x/2 for x >= 1; the new defect N^(1/p) delta is at most eta. (d) is applied in size kN.
The final text says that the constants do not depend on k, which is what this step needs.

**Words, inverse letters.** D_(s^-1) = -Psi(s)^(-1) D_s phi_N(s)^(-1) and D_(vw) = Psi(v) D_w + D_v phi_N(w) are exact. (3), (4), (5) follow, with
W^*W = 1, (1-P)W = 0 and (1).

**(6), (7).** Both displayed identities are exact (bimodule property; 1-P is a projection; Psi(g)^* = Psi(g^(-1))). Constants 1 + 4 = 5, then
N^(-1/q) <= 2 (delta/eta)^m with m = p/q, equal to 2 for p >= 2 and to p for p < 2. m > 1 exactly because p > 1.

**(8), (9).** The p-norm dominates the operator norm, so kappa <= 1/2 gives invertibility. 1-t <= 1-t^2 on [0,1]. For a relator of length l the
total is at most (l^2 + l) kappa. One may take C_1 = 10 (l^2 + l) K^2 eta^(-m) with l the longest relator, C_2 = 10 K^2 eta^(-m) + 2K/eta.
Neither k nor N occurs.

**Iteration.** Each step returns to M_k and chooses N afresh. Only def(phi_i) <= eta is needed. The distances sum to 2 C_2 def(phi). U(k)^S is complete.

**Numeric test** (check.py): S_3 with a letter of order 3, k = 2, N = 3, dim H = 10, p in {1.2, 1.5, 2, 3, 5}: 1710 instances of (2)-(7), no violation.

## 3. Attempts to break it

- Z^2 with Voiculescu matrices, p = 2: one pair may have a dilation with bounded error, but the N-fold multiples with N of order eta^2 n do not. So (d)
  fails, as it must.
- Infinite R: C_1 needs bounded relator length, so finite presentation is really used.
- Sp_2g(Z), g >= 3: stable with H^2(trivial coefficients) not zero; the theorem says only that the attached classes vanish. No conflict.

## 4. The changed passages of the claim

- New sentence, "What gives (d) its force is that one K must serve all matrix sizes in the unnormalized norm": right. For a fixed k the trivial
  representation on C^k gives (d) with K = 2 k^(1/p), so without uniformity (d) would be empty.
- Constants independent of k, required for all k: right, and enough for the proof. (c) "no smallness is asked of K": right.
- Operator norm: right. (c) holds with K = 2 for every group (take the trivial homomorphism), while (a) fails for Z^2 (Voiculescu). Optional: add these
  last words, since they finish the argument that the equivalence is false.
- p = 1: right, q = 1 and N^(-1) is of order delta.
- alpha: the quotation from Remark 3.5 of arXiv:2512.09180v2 is right and now complete. The criterion "stable iff alpha = 0 for every asymptotic
  homomorphism" follows from this claim and the two equivalences quoted there. The wrong sentence about (T_2) is gone.
- Garcia Morales--Glebsky: quotation right (journal, page 49). It is indeed in neither arXiv version (I searched v1 and v2 of 1911.11752).

## 5. Weakest point

(d) must hold with one K for all sizes. Checking (d) along a single sequence phi_n is not enough. "No earlier proof" was tested by me only with a few searches.

Queries: "Garcia Morales Glebsky Property of defect diminishing and stability ..."; "Frobenius stable groups unitary almost representations
Schatten norm stability arXiv"; "matricial stability crystallographic groups Eilers Shulman Soerensen C*-stability of discrete groups";
"De Chiffre Ozawa Thom Operator algebraic approach to inverse and stability theorems for amenable groups arXiv".


---

The two further reviews below were written before the last wording corrections. The review above is of the final text.

---

# Second review: sources, statements, consistency

VERDICT: correct
REVIEWER: ga-frobenius-ref-4
PROVER: ga-frobenius

**Scope.** This review covers sources, statements, and consistency with published results. I also read the proof once, line by line,
and found no error, but others are charged with that check. The proof itself cites nothing; all citations are in the claim file.

## Sources opened, and what they say

- **Garcia Morales and Glebsky, Int. Electron. J. Algebra 31 (2022), 49--54** (journal PDF). The quotation is on page 49 and is
  exact: "we do not know examples of (U(n), ||.||_p)-stable groups without the defect diminishing. Still, we do believe that such groups
  should exist." Theorem 3.5: for a finitely presented group and complete metric groups, defect diminishing holds if and only if
  `D_(S,R)` is at most linear near 0. This is (b) of the claim. Norm: example (2) on page 50 is `(tr |T|^p)^(1/p)`, with the remark that
  `p = 2` is the Frobenius norm, while example (1) has the factor `1/n`. So their `||.||_p` is unnormalized, as the file says.
- **arXiv:1911.11752** (the TeX source in `dl/`) does *not* contain the sentence about the belief. It is only in the journal version. The claim
  file cites the journal, so this is correct.
- **Fournier-Facio, arXiv:2512.09180v2**, last remark of Section 3. The quoted words are exact. The remark says that the class `alpha` of
  De Chiffre--Glebsky--Lubotzky--Thom vanishes if and only if the asymptotic homomorphism has defect diminishing, and that this
  holds for all of them if and only if the group is Frobenius stable with a linear rate. So the claim's conclusion (stable if and only if all these
  classes vanish) follows from the claim and the remark.
- **De Chiffre--Glebsky--Lubotzky--Thom, arXiv:1711.10238**: Theorem 5.1, the definition of the defect, and the examples of Section 2.

## Would the claim contradict anything published? I found nothing.

Known stable groups, unnormalized Schatten norms:
- groups with `[T_2]`, virtually free groups, the lattices of Bader--Lubotzky--Sauer--Weinberger, and the groups of Lubotzky--Oppenheim
  (arXiv:1807.06790) are proved stable by vanishing of second cohomology. That method gives a linear rate. Consistent.
- the groups of Fournier-Facio are stable because they have no approximable quotient. Nothing about their rate is published.

Known unstable groups: `Z^2` and `BS(2,3)` (De Chiffre et al.), nilpotent groups that are not virtually cyclic (Glebe, arXiv:2209.05425),
groups with a non-torsion cup product (Glebe, arXiv:2312.01533, all `1 < p <= infinity`). For them the claim says that (d) must
fail. I tested this on Voiculescu's pair in dimension `n`. A wave-packet dilation has error of order `n^(1/p - 1/2)`. Amplifying
until the defect is of order 1 multiplies it by about `n^((p-1)/p)`, which gives `n^(1/2)`: unbounded, as it must be.
A second test: for a cocycle with an obstructed deformation the defect is of order `e^2` at distance `e`. The claim then says the group is not
stable. That is right for `Z^2`, and no published stable group is known to have such a deformation.

Published non-linear rates: Becker--Mosheiff (`Z^d`) is for permutations with the normalized Hamming distance. No conflict.
Glebe, arXiv:2509.25869, on the vanishing of Chern characters for `k >= p`, says nothing about rates. No conflict.

The case `p = infinity`: Eilers--Shulman--Sorensen (arXiv:1808.06793) show that 12 of the 17 wallpaper groups are stable in the operator norm, while
`Z^2` is not. So the finite-index consequence of the claim is false for `p = infinity`. The proof does not reach `p = infinity`, since it needs
`N^(1/p)` to grow. So the hypothesis `p < infinity` is needed, and the claim respects it.

## Corrections (all small)

1. Limits: "Nothing is claimed for the operator norm" can be made sharper: the equivalence is *false* there. In the operator norm (d) holds for every
   group with `K = 2` (take the trivial representation), and `Z^2` is not stable.
2. (c): "with `K` as large as you like" can be misread. Write "no smallness is asked of `K`".
3. On Fournier-Facio's remark: add its next sentence, "However, our non-vanishing result says nothing about alpha". The author does not
   claim a superlinear rate; the present wording could suggest that he leans to it.
4. "for every unitary `V`" should be "for every nonzero unitary `V`".
5. The belief quoted from Garcia Morales and Glebsky includes `p = 1` and `p = infinity`. The file restricts the contradiction to `1 < p < infinity`,
   which is right. Say also that the sentence is missing in the arXiv version, so that readers do not look for it there.
6. Closest method in print, worth a citation: averaging after a Stinespring dilation in De Chiffre--Ozawa--Thom, arXiv:1706.04544, for uniform
   almost representations of amenable groups. It has no amplification and no statement about pointwise stability.

## The two further statement files

- `frobenius-stability-is-a-commensurability-invariant`. Lemma 2.13 of arXiv:2303.08943 has this number in the PDF and says what the file says (finitely
  presented `Gamma`, finite normal `N`, Frobenius norm). Lemma 3.0.1 of arXiv:2301.00476v4 is: for `Lambda` of finite index, `Gamma` is uniformly stable
  with a linear estimate if and only if `Lambda` is, for unitary groups with submultiplicative norms (Schatten norms included). It is given with a
  sketch of proof. The file describes it correctly. Add: (i) for the operator norm the statement is false, by Eilers--Shulman--Sorensen, Section 4,
  "In general matricial stability does not pass to subgroups of finite index"; the direction from `H` to `G` is their open question 2; (ii) their
  Proposition 4.12 already has the induced approximate representation.
- `contracted-subgroups-give-frobenius-stability`. The remark that stability of `SL_3(Z)` is not known agrees with arXiv:2512.09180. I looked for a
  conflict: for `Sp_2g(Z[1/p])` hypothesis 6 fails, and for `SL_n(Z[1/p])`, `n >= 4`, the conclusion is what one expects. Related idea in print, to cite: for "infranormal"
  subgroups (Kun--Thom, arXiv:2608.06222) a subgroup and its normal closure have the same image in every finite quotient. That is the
  finite-image form of "the p-adic direction is invisible". Their results are about soficity, not about this statement.

## Is it in print?

I found neither the self-improvement theorem, nor the finite-index theorem for pointwise stability, nor the contracted-subgroup theorem. The searches and
their limits are listed in my review of `rf-frobenius-stable-group-not-virtually-t2-proof`. Semantic Scholar lists four papers
citing Garcia Morales--Glebsky; web search adds Fournier-Facio, arXiv:2105.00516 (ultrametric norms). By title and search excerpt only arXiv:2512.09180
concerns this question, and it leaves the rate undecided. I did not open the other four.

## Weakest point

Priority, not truth. The argument is short and uses only standard tools (amplification, compression, averaging), so an unpublished or
differently worded version may exist. I would keep the sentence "we found no earlier proof" and claim no more.

---

# Third review: adversarial

VERDICT: correct
REVIEWER: ga-frobenius-ref-5
PROVER: ga-frobenius

This check was adversarial: I tried to produce a counterexample to the statement, then to show that (d) is too weak, and then read the
proof line by line. I found no error.

NOT CHECKED BY ME: the quotations from Garcia Morales--Glebsky and Fournier-Facio, and priority.

## (i) Attempts at a slower rate or a bad family

1. *Obstructed deformations.* Let pi be a representation with a cocycle z whose square is not zero in H^2. Then maps at distance s from pi have
   defect of order s^2, which looks like a square-root rate. With N copies the distance is s N^(1/2) and the defect s^2 N^(1/2) (p = 2). With the
   defect fixed at eta, the distance is of order eta/s and is unbounded. So such a group is not stable, unless new
   representations appear near N copies. So there is no stable group with this behaviour. Agrees with (c) => (b).
2. *Direct sums of small errors.* For a sum of maps, defects and distances add in l^p. A linear bound for each block gives the same linear bound
   for the sum, and a worse rate in the blocks is made unbounded by repetition. This is the mechanism of the proof, not an exception to it.
3. *Perfect groups with few representations.* Near the trivial representation phi = 1 + A, and the defect is at least c||A|| - C||A||^2,
   because the abelianized relators have a left inverse. Linear, as claimed.
4. *p near 1.* m = p tends to 1. The gain delta^(m-1) disappears, and at p = 1 there is none. The claim excludes p = 1. For each fixed p > 1 the
   constants are finite.
5. *p large.* q = p/2, m = 2, and N^(-1/q) <= 2^(2/p) (delta/eta)^2. The constants of one step stay bounded as p grows. All dependence is in eta and
   K. For p infinite the amplification costs nothing and the averaging gains nothing, in agreement with the remark on the operator norm.
6. *Known polynomial rates.* Z^d in permutations (Becker--Mosheiff) has a rate that is not linear, but for a normalized metric. There N copies
   do not change the defect, so the proof does not apply. No conflict.

## (ii) Is (d) too weak? Known unstable groups tested against it

*Z^2.* There is a dangerous candidate. Let P_n be the projection of L^2(T^2) onto the n-dimensional space of theta functions of degree n. The
commutators of P_n with the two coordinate unitaries have Frobenius norm O(1), and the compressions are close to clock and shift. So a single
Voiculescu pair, with defect about n^(-1/2), does satisfy the inequality in (d) with a bounded K. If that were enough, the claim would be false.
But (d) is required for all phi with defect at most eta, so also for N copies with N of order n, and there it fails for every Psi and
W, with p = 2. Proof: let u, v be N copies of the pair, uv = w vu, w = exp(2 pi i/n). Let U, V be commuting unitaries, W an isometry,
x = W*UW - u and y = W*VW - v, with ||UW - Wu||, ||VW - Wv|| <= K. Put a = u + x, b = v + y. Since W*UVW - ab = W*U(1 - WW*)VW has trace norm at most K^2,
||ab - ba||_1 <= 2K^2. Multiply ab - ba by u*v* and take the trace. The zeroth-order term is (w - 1) n N. The terms of
first order are (w - 1)Tr(y v*) and (w - 1)Tr(x u*), up to unimodular factors, each at most |w - 1|(nN)^(1/2) K = def K <= eta K. The second-order term is at most 2K^2. So

    |w - 1| n N <= 4K^2 + 2 eta K.

With def = |w - 1|(nN)^(1/2) between eta/2 and eta the left side is def^2/|w - 1| >= eta^2 n/(8 pi), which is unbounded. So Z^2 violates (d). This
does not use the claim.

*Surface groups, and every relator r in [F,F].* Let phi be a projective representation with phi(r) = w. Expand
Psi(r)W - W phi(r) by Fox calculus and take the trace against W*. The first-order terms of s and s^(-1) cancel up to O(K^2), because the exponent sum of every
letter is 0. So |w - 1| dim <= C(r) K^2, and the same choice of N violates (d).

*BS(1,2) and amenable groups with their regular representation.* Foelner projections, also smoothed ones, give a bounded error for one map at best. The error for N copies grows
like N^(1/p) unless a new dilation is found. For BS(1,2) the instability is linear: a cochain b in a finite-dimensional V with db very small and b far from
cocycles. A dilation to a larger representation does not help, since after averaging the error K N^(-1/p) is small compared with the size
of b, and compression to V gives a cocycle near b, up to second-order terms. I did this case only as a heuristic, for I found no way
around the general proof.

I conclude that (d) is not too weak. What saves it is that K must not depend on k.

## Line by line

- (1), (2): conditional expectation; Hoelder for p >= 2; for p < 2 the inclusion of Schatten classes; ||.||_p <= ||.||_q as q <= p. Right.
- N = floor((eta/delta)^p) >= 1, since delta <= eta, and N >= half of it. The defect of N copies is N^(1/p) delta <= eta. Right.
- D_(s^-1) and D_(vw): recomputed. Right.
- (5): the constant 2 l K. Right.
- The formula for theta(gh) - theta(g)theta(h): E(ab) = E((a-a0)(b-b0)) + a0 b0 by the bimodule property. Right. P is not assumed to commute with
  anything, and H may be infinite-dimensional, as all operators that occur have finite rank.
- (6): 1 + 4 = 5, then 2^(1/q) <= 2. Tested by machine on random data for p = 1.2, 2, 3, 6: the quotient of the two sides was at most 0.11.
- (7), (8): 1 - t <= 1 - t^2 on [0,1]; invertibility from kappa <= 1/2. Right.
- (9): l kappa + l^2 kappa; all factors are contractions. This is where p > 1 is used. Right.
- Step 4: the conditions on delta_0 are preserved, as the defect decreases; geometric series; k is fixed, so the limit exists. Right.
- (a) => (c) => (d) and (b) => (a): trivial, checked.
- The constants depend only on the presentation, eta, K and p.

## Corrections

None needed. Optional: (1) say in the claim that the independence of K from k is what gives (d) its force, with the theta-function
example; (2) say that the argument needs an unnormalized norm because N copies must increase the defect.

## Weakest point

In the proof, none that I could find; the step on which everything rests is (6). In the claim, the paragraph on the classes alpha: "stable if and only if alpha = 0
for every asymptotic homomorphism" needs the two cited theorems in the form quoted, and I did not check these.

## Web queries

"defect diminishing stability unitary groups Schatten norm linear rate finitely presented group Glebsky". It returned the paper cited in the
claim (arXiv:1911.11752). I saw only excerpts, and nothing in them contradicts the claim.

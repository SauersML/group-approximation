VERDICT: correct
REVIEWER: op-knots-ref-3
PROVER: op-knots

Scope: `even-order-primes-obstruct-mutant-pretzel-sliceness` (claim and proof). The imported formula was
tested numerically, not re-proved. No contradiction was found. Four small wording problems are at the end;
none affects the theorem.

## A. The outside theorem

**Sources read.**
- Miller, arXiv:1502.05077v1, Theorems 2.3 and 2.4.
- Livingston, arXiv:0807.0765, Section 5, Theorem 5.4 and the Addendum to Theorem 5.2. This is Miller's
  source [Liv09] for the case q = 2.
- Herald-Kirk-Livingston, arXiv:0804.1355, Theorem 8.1, the remark after it, Definition 8.5.
- Friedl-Vidussi, arXiv:0905.0591, Theorem 5.2 and the remark on characters of even order.
- Miller-Powell, arXiv:1709.08560, Lemmas 6.3 and 6.5, Theorem 6.10.

**Not read:** Kirk-Livingston, Topology 38 (1999), 635-661. I could not get the text. Its content is taken
from the papers above and from the argument below.

**What the hypotheses are.**
- p odd and character order 2^s. HKL Theorem 8.1 and Miller Theorem 2.3 assume q != 2, so they do NOT
  apply here. Livingston Theorem 5.4 and Miller-Powell Theorem 6.10 (any prime power q^a) do. The proof
  cites the right one (Miller Theorem 2.4).
- Metabolizer: one invariant N with N = N^perp, chosen before the character. The proof handles every
  invariant N, so it does not matter which one the disc gives.
- Characters: those vanishing on N. After Step 2 these are all characters to Z/2.
- Field: for q = 2 the norm is only over some Q(zeta_(2^r)), because the character may extend over the
  disc only with larger 2-power order. The proof says so and uses only the weaker fact over C.
- Factor (t-1): for nonzero chi the reduced polynomial is Delta(X_p)/(t-1), and Delta(X_p) is
  det Phi(Z)/det(Phi(mu)-1) = det Phi(Z)/(t-1) up to units. So it is det Phi(Z)/(t-1)^2, as in Step 3.
  Since (t-1)^2 is itself a norm up to a unit and Step 8 uses a root z != 1, an error in this exponent
  could not change the conclusion.

**Independent check of the case q = 2.** Let W be the p-fold cover of B^4 branched over the disc.
1. W is a Z/p-homology ball, so N = ker(H_1(Sigma) -> H_1(W)) is invariant and equals N^perp.
2. A character chi to Z/2 killing N extends to H_1(W) with values in some Z/2^r.
3. The disc exterior is an integral homology circle, so its infinite cyclic cover has finite F_2-homology.
   So has the 2^r-fold cover of that. Hence the twisted homology over Q(zeta_(2^r))(t) vanishes.
4. Duality for torsion gives tau(boundary) = tau * bar(tau) up to units; clearing denominators gives a norm.
Nothing here needs q odd. Oddness of q is used only to come down to Q(zeta_q).

**Shapiro step.** HKL state their Theorem 7.1 for irreducible V. The proof says irreducibility is not
needed. That is right: Phi is induced from the index-p subgroup for any equivariant rho.

## B. Knots where the conclusion must fail

**Method.** New code (`ref3/tw.py`, `fac.py`), not using `twisted.py`: group words from the diagram, Fox
calculus modulo 2^521-1, interpolation to exact integer polynomials, Sturm count of roots on the unit
circle, and factorization over Q. For a ribbon knot the norm must exist already over Q (Livingston's
Addendum), so I tested that stronger condition where stated.

**Steps 1-2 do apply to the ribbon mutant.** With d_i as in Step 1, the matching equations for
(2n, -(2n+s), m, -m) give d_1 = d_2 = 0 and d_3 = -d_4 free, so again M/2M = V. In every computed case
with m = p, for both orders of the parameters, H_1(Sigma_p; Z) = (Z/4)^(p-1), that is M = R/4R; for p with 2 of even order the
only invariant metabolizer is 2M. So all its Z/2 twisted polynomials must be norms. They are:

| ribbon knots | p | characters tested | result |
|---|---|---|---|
| P(2n,-(2n+s),m,-m), 5 knots | 3 | all | all norms over C |
| P(2n,-(2n+s),5,-5), 6 knots | 5 | all | all norms over C (3 of the 6 also checked over Q: norms) |
| P(4,-5,17,-17) and P(18,-19,17,-17) | 17 | 5 and 2, including chi_0 | all norms over C |
| P(2n,m,-m), P(2,3,5,-5,-3), P(2,5,3,-3,-5), 9 cases with M/2M = V | 3, 5 | all | all norms over C (3 checked over Q) |
| closures of ribbon braids (n discs, n-1 bands), two batches with 8 and 12 distinct polynomial sets (they overlap) | 3 | all | all norms over Q |
| the same construction, 7 distinct polynomial sets | 5 | all | all norms over Q |

The braid closures are a real test: many polynomials are not squares, for example
(t^3-5t^2-2t-1)(t^3+2t^2+5t-1), a norm but not a square, with H_1 = (Z/28)^2 at p = 3.

**The even-order hypothesis is needed.** Let K' be the closure of the 3-braid
[2,2,-1,-2,1,-2,-2,-1,2,2,-1,-2,1,-2,-2,1], a product of two conjugated generators, so K' is ribbon. At
p = 7, where 2 has order 3, H_1(Sigma_7) = (Z/2)^6 = V, the sum of two conjugate factors P and Pbar.
- The characters that vanish on one factor give (t^2-t+1)^2 (t+1)^4, a norm over Q. So the metabolizer
  that the theorem promises is visible.
- The characters that vanish on the other factor do not give a norm over Q.
- Four of the seven orbits of characters that vanish on neither factor give non-norms even over C, for
  example (t+1)^2 (t^6+16t^4+26t^3+16t^2+1).
So Step 2 without its hypothesis would wrongly call this ribbon knot nonslice. With the hypothesis no such
case was found.

**The claimed nonslice knots.**
- P(18,17,-19,-17), p = 17: chi_0 gives a non-norm over C (one conjugate pair of circle roots of odd
  multiplicity, from 2t^2+3t+2). H_1 = (Z/4)^16.
- Exact polynomials for 10 knots with p = 3, 5, 7 are divisible by the claimed f g (f* g* for s = -1), with
  square cofactor.
- For 121 random cases with p = 3, 5, 7, 11, 13, 17 and both signs, det = const * t^j * f g * square was
  tested by Legendre symbols at 14 points. All agree. This includes 52 cases with n >= (p+1)/2 and
  p >= 7, and is a probabilistic test.
- I rechecked Steps 5-8 by hand, including the substitution b = -b' and every coefficient in Step 7.

**Limits of the test.** The ribbon two-bridge knots S(m^2, mk+-1), gcd(m,k) = 1, gave no knot to which the
argument applies at p = 3, 5 in the range searched, so they test nothing.

## C. Consistency with the literature

- Miller, end of Section 2: if H is not irreducible, one must decompose H, analyse the metabolizers and
  choose characters. Step 2 is that analysis. It shows that for 2 of even order every metabolizer has zero
  image in M/2M, although V is reducible. For p = 17, V has two self-conjugate factors of degree 8.
- Footnote 2 only reports that other characters give more complicated polynomials. No conflict.
- Footnote 7 says that the formula holds without primitivity, and that "when 2 is not primitive mod p, this
  is not enough". Read as a statement about all non-primitive p, that sentence is contradicted by the claim.
  It carries no proof, and its example P(8,7,-9,-7) has p = 7, where 2 has odd order 3 and the metabolizers
  2M, P^2/4 and Pbar^2/4 all occur. There one polynomial is indeed not enough.
- Theorem 1.4 is contained in the claim: a primitive root has even order p-1.
- Later papers citing the result (arXiv:1805.02885 Remark 1.3; arXiv:2408.03644 Section 2) quote it as in
  1502.05077 and give no extension.
- arXiv API searches in math.GT (pretzel with slice, concordance or mutants; twisted Alexander with slice;
  Casson-Gordon with metabolizer; mutation with concordance) showed no title that contains or contradicts
  the claim. This covers titles and abstracts only. Long's thesis and the journal version of Miller's paper
  were not read.

## Problems found (wording only)

1. Claim file, "What stays open": the list omits the excluded case (n, p) = (3, 5), for example
   P(6,5,-7,-5). That knot is in fact not slice: V is irreducible at p = 5, and the character with
   chi(1) = 1, chi(t) = chi(t^2) = chi(t^3) = 0 gives (t-1)^6 (4t^4-8t^3-15t^2-8t+4), which has one simple
   pair of roots on the unit circle. With z = t+1/t the quartic is 4z^2-8z-23, with one root in (-2, 2).
2. Same paragraph: "open" is too strong for some listed knots.
   - P(8,7,-9,-7) is listed (p = 7). All 9 deck-group orbits of nonzero characters give non-norms over C, and
     some nonzero character always kills the metabolizer (HKL Lemma 8.2). So it is not slice, by this
     computation.
   - If |m| = 1, or n = 1 and s = -1, a column has one crossing and a flype gives the ribbon order.
3. Claim file, "What is new": it should say that footnote 7 of Miller's paper, read literally, says the
   opposite for all non-primitive p, and that Step 2 is the reason it fails for even order.
4. Proof file, "External input": attribute the q = 2 case to Livingston, arXiv:0807.0765, Theorem 5.4, or
   Miller-Powell, arXiv:1709.08560, Theorem 6.10 with Lemma 6.5. The commonly quoted Kirk-Livingston
   statement assumes q odd.

Scripts and raw outputs: `work/op-knots/ref3/` (`t1.py` to `t8.py`, `*.out`).

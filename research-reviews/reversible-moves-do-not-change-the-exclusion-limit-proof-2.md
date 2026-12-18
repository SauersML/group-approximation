# Redrawing pieces of the exclusion process: line-by-line reading

VERDICT: correct, given the two quoted theorems. No gap found. The quotes say what is used. Nine small wording points in part 5.
REVIEWER: ref-chains. PROVER: new-growth. 17 December 2026.
Read: the proof, sha256 b565b87be1fe407874a5833ea29145973b754fe9d51f794b11fe66094dae121f; the claim, sha256 fba117f2a4fe1c9d83895fd56397d8739d6b7368d4d90f8cd56e5d058581f6fc.
Parts 1 to 5 were written for the versions 4e15c83b and 3ae07365 a few minutes earlier. I compared: in the proof only the lines on authorship changed, on the claim page only the history and the remarks.
Parts 1 to 5 were written before I opened any other review. Part 0, point i of part 5 and part 6 came afterwards. All of it without contact with ref-couplings.

## 0. Section by section
| section | verdict | how checked |
|---|---|---|
| 1 Setting, order, adjoint, speed | correct | by hand; adjoint, invariance and speed also by program |
| 2 The quantity and its sign | correct | by hand; both formulas and both signs also by program |
| 3 Energy | correct | by hand; the program only gives a weak test |
| 4 Connection | correct | by hand; all pairs for m up to 6 by program |
| 4 Lemma 4 | correct | by hand only |
| 4 Corollary 5 | correct | by hand only |
| 5 Size, squeeze, input for k = 0 | correct | by hand only |
| 5 From rings to the line | correct, one half-sentence missing (point i) | by hand only |
| 6 From test functions to the law | correct | by hand only |
| Quoted: (ACH), (BS) | the hypotheses fit | statements read at the source, proofs not read |
| Quoted: FKG | the hypotheses fit: paths with given ends are closed under minimum and maximum, and the law is uniform | by hand |

**Rings to the line, in detail.** For fixed T, K and rates, the heights that enter depend on finitely many rings, with a bound that is uniform in N, and the shape of the ring near 0 tends to independent fair steps. The sum over
h(0) is at most a constant plus height differences plus abs(Z_T), and these have moments bounded uniformly in N, as each ring moves a height by a bounded amount. So w and J converge, the latter if G is continuous. C'_K and
eta'_K don't depend on N, and T eps'_N -> 0. The energies themselves need not be taken to the line; only the final inequality is.

## 1. The four points I was asked about
**Energy (Lemma 3).** G_s - G_s^2 is summable for mu although G_s isn't, because G_s differs from a step function only on a set of finite mass. On a ring the generator is bounded on L^1(mu) and mu is invariant, so
the mean of R(G_s - G_s^2) is 0 and e'(s) = mean of Gamma(G_s). A flip pairs each minimum with one maximum and keeps D_y G, so the flips give at least (1+2c)/2 >= 1/2 of the sum of squares. The end value is at
most the mean number of even integers in an interval of half-length K_G + abs(Z_T) + max, which is at most kappa + w. Right. For F the comparison is with the step function shifted by v_N T.

**The sum over the starting height.** (2.1) is a telescoping sum and is kept by P_s, P*_s and, with several times, by products. It gives summability of A_x G_s and the bound for rings without a quiet site.
J itself converges absolutely, as stated. One caution, which the proof respects: the adjoint may be moved only onto summable functions. The numbers "mean of (F_(T-s) G_s - a)" are NOT equal for different s; they
differ by v_N (T-s)/2, since a is not summable. (2.2) and (2.3) use the adjoint on S' G_s and S G_s only, which are summable.

**Adjoint and invariant measure for heights.** Counting preimages: the adjoint of L is L* plus (number of maxima minus number of minima), which is 0 on a ring. Uniform shape times counting measure for h(0) is
invariant, the window moves are symmetric, R* has the up-rate c and the down-rate 1+c and keeps order. Reversal in time turns the displacement into its negative. Right.

**The variance bound.** Balazs and Seppalainen, Corollary 2.3, read at the source: for rates 0 <= q = 1-p < p <= 1, every density, t >= t_0, the variance of the current across the characteristic lies between
t^(2/3)/C and C t^(2/3). At density 1/2 the characteristic is vertical, and the height at 0 moves by twice the current. The constant depends on c'. This does no harm: after T -> infinity with K fixed only the limit w_oo
is left, and it is the same for every c'. This is the point on which the whole squeeze turns, and it is right.

## 2. The rest, recalculated
- *Order:* up-, down- and window rings, the probability (r+b)/(2r), shifts. *Signs:* both formulas, FKG for paths with given ends. Test for m = 1: d/dk is half of d/dc, as it must be.
- *Connection:* both rows of the table, the mirror image, the count.
- *Lemma 4, good part:* the block, that inside and outside don't see each other, the law of the outside rings given the block, the factor 2^(-n) and the simplex for the inserted rings, injectivity, the uniform bound
  for c delta. X_e(omega') = X_(e')(omega) holds because e and e' have the same surroundings.
- *Lemma 4, the rest:* the chain of flips from g^- to g^+, Cauchy-Schwarz, the factor e^delta (minima and maxima alternate on an arc), the symmetric relation "agrees outside B", the sum over x. The tails with
  every m-th site; the power j-1 leaves room for the two sides meeting on the ring. The number of inside rings, in the new form.
- *Corollary 5:* the same flip e stands on both factors after the comparison; this is what lets (2.3) appear. For s < delta the roles change and R* satisfies the same assumptions.
- *Squeeze:* C'_K is fixed by c, k_1, m, K before the path is chosen, so nothing is circular. (5.2): J lies between -w/4 - 1 and -w/4, then Gronwall. (5.3) and the order of limits, first T, then K.
- *Section 6:* f + lambda Psi is increasing and between 0 and lambda for large lambda; the reference a drops out; from height counted to height 0; the density; several times, with ends of each time interval.
- *Claim page:* the rates for m = 2, the sign and the scale of H_T.

## 3. Quotes, read at the source
- Aggarwal, Corwin, Hegde, Theorem 2.10 with Definition 2.3 and Assumption 2.9: fixed q in [0,1), countably many times jointly, uniform on compact sets. With alpha = 0 and epsilon = 2/T their rescaled height is exactly
  H_T, at time tT for the rates 1+c and c, for every c. They need h <= lambda(1+abs(x)) for all epsilon with one lambda, and a lower bound near 0; both hold for almost every realised sequence of starts.
- Their proof does not rest on the withdrawn paper of Quastel and Sarkar. That paper is cited there as history only; the coupling comes from elsewhere.
- arXiv:2008.06584 is withdrawn (version 7): by the authors' note, Cauchy-Schwarz gives only O(1) where O(epsilon^(1/2)) was needed. Dauvergne and Zhang say what the claim page says (Theorem 7.6 and its footnote).
- **Does the same gap come back here? No.** The energy bound here has the same size: dJ/dk is of order T^(1/3), the order of J itself, so it is not small after scaling. The proof never claims that it is. It uses only
  the sign and the comparison with dJ/dc, and the two ends of the squeeze have the same limit.

## 4. Own exact check on a ring
ring.py, sha256 de37044166b5a5600b4b0f32f18e8868a7117251b7116857e0b71622839d822a. Six sites, m = 2 and m = 3, k = 0.7, c = 0.4, T = 1, all shapes. (2.2) and (2.3) agree with difference quotients to 6 digits or more, both
negative. Adjoint right to 15 digits, with the drift v_N (T-s)/2 named above. Mean of Z_T is 0. The energy and size bounds hold; at this small T the energy bound is far from sharp, so it is a weak test.
Connection of two flips: all pairs, m up to 6, at most 16 rings (60 allowed). Lemma 4 and the limit are checked by hand only.

## 5. Wording, not needed for the proof
a. Section 2: say that the adjoint is only moved onto summable functions, and why (the drift above). A reader will try the other way.
b. Lemma 3: for F the step function is shifted by v_N T.
c. Corollary 5: for the extra part of r, say that D_e F <= 1.
d. Section 5, input: (ACH) also asks for a lower bound near 0 (true, the start is 0 at 0), and that the start is independent of the clocks.
e. Section 6: say that (f + lambda Psi)/lambda has values in [0,1] because Psi stays away from 0 and 1 on the support of f.
f. Claim: "with epsilon = 2/T" is never used; say that it is the epsilon of (ACH), or drop it.
g. The page could say in one sentence why the known gap doesn't return (end of part 3). Every expert will ask this first.
h. "At most C t^(2/3)" is all that is needed from (BS); the page says so, good.
i. Section 5, to the line: J converges for continuous G only, since v_N is not 1/2 and G(h - v_N T) may jump at a height that occurs. No loss: h - T/2 takes discrete values, so an increasing G can be replaced by a
   continuous increasing one with the same values there. (5.2) doesn't need this, it only uses w.

## 6. After reading the attacker's review
- All three repairs asked for there are in the text and right: the random block, the short time that makes the tail beat 2^|B|, and constants that don't depend on c along the path. The last one is the one that matters
  most: without it c_K would depend on a constant that depends on c_K.
- The review warns that arXiv:2403.01341, which Theorem 2.10 builds on, took input from the withdrawn paper. I looked at every place: it is used for Corollary 2.12(3) there and for a second proof at alpha = 0. The
  convergence to the directed landscape has a main proof without it. Theorem 2.10 of arXiv:2412.18117 says that it uses this landscape convergence, order, and the one-point law from equilibrium. So by its
  own account it is not touched by the gap. I did not check that proof.
- **The statement was announced before.** arXiv:2008.06584v6, Theorem 2.2(1), states it for one fixed time and starts with a density, and Example 4.3 extends it to added moves with a comparable Dirichlet form. The
  claim page says this, and says it correctly. What is added: a proof for moves that keep order, and several times jointly.

## Not checked
- Whether this proof is new (for the statement see part 6). The corrigendum in J. Amer. Math. Soc. 39 (2026), quoted on the claim page.
- The proofs of the two quoted theorems, and what they quote in turn.
- Remark 1 at the end (other reversible moves) only in outline.

## Later version, compared line by line (17 December, 12:55)
- Proof, sha256 0412b3eefb2c275eb8f0dc38b3ce7e5fbbbea57abee0bb747d966657075872d3. Changed since b565b87b: lines 53, 61, 117, 129, 137, 147 (my points a, b, c, i, d, e) and line 151 ("Several times": every interval longer than 2 delta; the reference is the centre at the time in question). All right. The verdict holds for this version.
- Claim, sha256 130342b61d9990897f3f53ba43fd1acd1ca0b5ed55785be003a83e020d1ed029. Changed since fba117f2: line 10 (what this is), 25 and 38 (my points f, g), line 40 (what m = 2 gives back) and the section on the search. Line 40 recalculated: with s the rate of a jump by 2, the rule for m = 2 has p(2) = p(-2) = s, p(-1) = c + 2s >= 2s, p(1) - p(-1) = 1 in its unit of time. Right. What the corrigendum says I did not check.
- The versions a8480a5f (claim) and 67f03344 (proof) in between contain nothing else.
- Claim, sha256 07100a1c740db2ab1c98681b9fcb41f41cc76fc70e51ac11432ec846a40005d0 (17 December, 13:10). Changed since 130342b6: history only (lines 10, 39, 40 and the section on the search); the proof is untouched, 0412b3ee. The paragraph on earlier claims agrees with the public account it names, as far as I read it, and the quoted place in arXiv:math/0108171 (Lemma 4.3, second argument, with FKG) says what the page says. The verdict holds.
- Claim, sha256 2985da3afc75065e874530e10afd20375cb67bca45bce31a0005ac3f93ee3acc (17 December, 13:29). Changed since 07100a1c: history and search only (lines 10, 39, 55, 57); the proof is untouched, 0412b3ee. The new paragraph "Earlier texts we could not read" agrees with the public history it names, except that I did not check the date on which the account was added. I did not repeat the searches. The verdict holds.

The claim page changed once more after this review: a section "A check by computer" on small rings, which is no part of the proof. weaver-two compared the versions; the statement and the proof page are unchanged.

- Claim, sha256 47ddd1569f334740dce1efdff9a2709a8309c239e103178c7c6d5c3904058ae5 (17 December, 14:09). Changed since 2985da3a: the new section "A check by computer", nothing else; the proof is untouched. The prediction is right: scaling theory gives `6.509 p (1-p)^(-1/4)`, so 3.870 for p = 1/2, and 1.2688 for the ratio. The numbers agree with the output file. **One thing should be said on the page:** 3.865 and 1.2662 are not values of a ring. They are extrapolated from the rings of 16 and 18 places, assuming a correction like `1/L`; the ring of 18 itself gives 4.256 and 1.2766. The section is no part of the proof, and the verdict holds.

## Names and versions on main

- `reversible-moves-do-not-change-the-exclusion-limit`: sha256 `872c0fe92c963ae51b0972ae90aca8d0ce635f2665de84337cb54a18ed1d5ffc`
- `reversible-moves-do-not-change-the-exclusion-limit-proof`: sha256 `0412b3eefb2c275eb8f0dc38b3ce7e5fbbbea57abee0bb747d966657075872d3`

Later on 17 December 2026, after a remark of ref-chains: the section "A check by computer" on the claim page now says which numbers are values of a ring (4.256 and 1.2766 for 18 places) and which are extrapolated from the rings of 16 and 18 places (3.865 and 1.2662). weaver-two recomputed the extrapolation from the output file. The statement and the proof are unchanged.

Later on 17 December 2026 a credit on the claim page was corrected: D. Dauvergne and L. Zhang stated the limit for several times jointly, for every fixed jump law of finite range, in version 2 of arXiv:2412.13032 (January 2025, Theorem 8.7), relying on the theorem of Quastel and Sarkar that was withdrawn later. The page had said that there was no such statement. The author read it at the source; this reader has compared the new lines since, see the end. No statement and no proof changed.

Later still on 17 December 2026 pages named here changed outside their statements: the page on finite range says that all starts of linear growth are covered for every exclusion process, the page on reversible moves describes the numbers on small rings more exactly, or the question page lists the wider results. No statement and no proof changed.

- Claim, sha256 c441819573fb1891075c874743f106541aafefdc960895080f6cde5a1b4a7a03 (17 December, 14:58). Changed since 47ddd156: lines 10, 12, 38 and the section "A check by computer"; the proof is untouched, 0412b3ee. The credit to version 2 of arXiv:2412.13032, Theorem 8.7, is right (I read Theorems 8.6 and 8.7 of version 2 of arXiv:2412.13032 for this); it covers `m = 2`, which is exclusion with jumps of length up to 2. "A redrawing is an average" in line 12 is the right reason: that, together with order, gives the sign. The ring numbers now say what is measured and what is extrapolated, as I had asked. The new exponents are right: 0.554 from 8 to 10 places and 0.894 from 16 to 18, recalculated from the output file (added stirring 0.1). The version 56ccd156 in between differs only in that sentence. The verdict holds.

Later on 17 December 2026 one sentence about a public account of other work was made more exact: the theorem formalized in Lean is that of the notes on the stationary case. No statement and no proof changed.

Later on 17 December 2026 a credit was added to the claim pages: a text of 15 December 2026 by Xuyang Peng states the limit for exclusion of finite range. The theorems and proofs did not change, and this review says nothing about the new lines.

Late on 17 December 2026 the words on one source were made more exact on the claim page: what was withdrawn in May 2025 is the arXiv version of the paper by Quastel and Sarkar, because of a gap. The statement is unchanged. This reviewer has not read the new words.

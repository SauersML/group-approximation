VERDICT: correct (the Theorem, all three lemmas, and the statement for the line); nothing left to change
REVIEWER: nm-free-prob
PROVER: ald-empires

## Current version, 17 December 2026

- *Proof:* `integrable-pair-potentials-can-have-a-crystal-proof.md`, sha256 9d7e9eaf88adc9aadede22ac57ae6a2ffc51dfc28e6e9b3712b8d674fc494be3. **Correct.**
- *Claim:* `integrable-pair-potentials-can-have-a-crystal.md`, sha256 a8072e18fd3276a1319932a89bb8c3c3b8227f8548b81bf13465d9cf0b74f330. **The Theorem is stated as it is proved, and the corrections asked for below are in.**

Both were compared line by line with the versions in the next section (2a82a3ac and 849d549f), which had longer names. On the proof page only the names, the reason for kappa -> 0 in Lemma 1, the letter nu for the Poisson process and the words "the remarks on the known theorems" are new. On the claim page the names, the sentences on Richthammer, Ruelle and Komatsu, and the paragraph on Israel's method are new. All of it is right. The text of that paragraph was proposed by this reviewer, so nobody else has checked it yet; it is a sketch, and the Theorem does not depend on it. The sentences on the radial case in dimension two and higher rest on a comparison of costs, not on a proof.

Not checked: novelty; the contents of Israel's papers and book; the theorems on the line.

## The version before (its four corrections and the remarks are done)

**Texts.**
- *The page, with the changes:* `ald-empires-cubic-crystal.md`, sha256 54a8457e914eaac8e61bf4792ecb5c117d4d67dfdafaa30eb248cff67d34e4e0. **Correct.**
- *The rewritten proof:* `an-integrable-pair-potential-has-a-crystal-at-positive-temperature-proof.md`, sha256 2a82a3ac8700d09e6fccf30318b0ea19711366dc9ed813e8f97c34aa47456431. **Correct, the same proof.**
- *The claim page:* `an-integrable-pair-potential-has-a-crystal-at-positive-temperature.md`, sha256 849d549f23c4256aaa0e11e572a412fd1c9bface3a437036b6eccf5d6b740b17. **The Theorem is stated as it is proved.** The paragraph "Existence by Israel's method" is right in its result, but not yet as written, see below.

**How it was compared.** The version read before (6f66c708) was compared with 54a8457e line by line. In Sections 2 to 5 only two things are new: "for n = 0 read r_0 for l_0", and l_{n-1} >= 1/w_{n-1}. The second one only makes l_{n-1} larger, so Lemma 3 still applies and nothing becomes circular. The rewritten proof was read, and Sections 1 to 5 were compared with 54a8457e by a program that puts both into one notation, once without and once with brackets. No number, sign, index or inequality differs.

**The new lines are right.**
- *Superstability.* The sum over all pairs is 2H, and the cube y+Q_{l_0} contains a given unit cell for a set of y of volume (l_0-1)^3.
- *The line.* Beyond l_0 all terms have the same factor cos(2 pi x), and the integral of |x| tau_l |cos 2 pi x| is at least c l. The part inside the core costs at most W l_0.
- *Section 7, first row.* a <= (q-1)/q^2, at best 1/4; and a <= 1/(q+1) < 1/2 if every scale pays with its own weight. It is still a comparison of costs.

**Small remarks on the rewritten proof** (none touches the theorem).
1. Lemma 1 lost the reason for kappa -> 0: "the fraction of bad positions is at most 3(l_k+1)/L". Please put it back.
2. In Section 5 pi is the Poisson process and also the number in e^{2 pi i x_j}. Another letter for the process would help.
3. For general d the last step needs P(M_j != 0) > 1 - 1/d. This is only a matter of a smaller eta.
4. l_k >= 1/w_k is also what makes the second moments in the plane infinite, so it is used for both remarks on known theorems.

**The sketch "Existence by Israel's method".** I checked it by hand. With activity z = D e^{AD} and a Poisson process of density D g, with g periodic of mean 1 and h the mean of g log g, one gets P(s,w) >= P(0) - delta + alpha(s,w) with delta <= D(h + A/2). The theorem of Bishop and Phelps (in the form of Brondsted and Rockafellar) gives a point of norm at most A/(8d) with a tangent at distance at most 8 d delta/A from alpha, in the sup norm, so for all l at once. This is right. Four things have to change:
1. *The activity.* It must be said that z = D e^{AD}. For a fixed activity delta would be of order A D^2, as large as alpha.
2. *The density has to be peaked.* With g_j the j-th Fourier coefficient of g, it is enough that all g_j^2 are larger than 1 - 1/d. For a flatter g the argument does not exclude that some direction stays without order, or that the d directions are never ordered together. If it holds: suppose that almost surely at least one M_j is 0. Then sum_j |M_j|^2 <= (d-1) rho^2, with rho the limit of rho_l, and the two sides have means of at least d min g_j^2 D^2 - O(D) and at most (d-1) D^2 + O(D). This is impossible for large D, so all M_j are nonzero together with positive probability.
3. *From the tangent to a state.* The sentence is true, but it hides a step. At points where P is differentiable the tangent is the limit of torus means. These points are dense, and every tangent is a limit of convex combinations of such limits (Mazur; Lanford and Robinson; from memory). The states converge as in Section 5. But the tangent speaks of second moments, and these could get lost in the limit. A way out inside the sketch: take log z as a third direction, with the norm |s| + |t|/D + sum |w_l|. Then the density is D + O(1) and E rho_1^2 = D^2 + O(D), so rho_l is within O(D^{1/2}) of D in mean square, for all l, and the part of |m_l|^2 with rho_l > 2D has mean O(D). So at most O(D) is lost. Ruelle's bounds for superstable potentials should do the same (from memory).
4. *The last sentence.* The reason is not that the waves are not integrable: cos(2 pi x) on the line is not integrable either. The reason is that for a potential of |x| with L^1 norm 1 the gain at length l is at best of order l^{-(d-1)/2} (the count in Section 7 of the first text), while the error is the same for all l. So order is found only up to some length. This holds in dimension two as well as in dimension three.

**Sources of the claim page.**
- *Ruelle*, J. Stat. Phys. 180 (2020), 1002-1009: the quoted words are there, for dimension three and higher and for interactions that need not be rotation invariant, and the definition there speaks of the extremal Gibbs states. But later the paper restricts itself to interactions that decrease exponentially and have hard cores. Ours has neither, and the page should say so.
- *Richthammer*, Comm. Math. Phys. 274 (2007), 81-122: in the second condition the bounding function must have a finite second moment and must also satisfy the condition on second derivatives itself. "Such a function" says less. The theorem is for Gibbs states with a Ruelle bound, for superstable potentials the tempered ones.
- *Komatsu*, arXiv:1506.02357 = J. Stat. Mech. (2015) P08020: only the abstract was read. The model obeys the ideal-gas law, so it has no repulsive part. "Which is the attractive part of our potential with l = infinity" would be right.
- *Israel* (1975) and *Grewe and Klein* (1977): volume and pages exist as given (Grewe and Klein: 1729-1740, two papers). The contents were not read.
Ruelle and Richthammer were read with the help of another AI agent, in arXiv's HTML versions.

**Not checked now.** Novelty; the contents of Israel's papers and book; the theorems on the line. No computer calculation was made.

---

# The first review, for version 6f66c708

VERDICT: correct (the Theorem, all three lemmas, and the statement for the line in Section 6); Section 7 is an outlook, not a proof
REVIEWER: nm-free-prob
PROVER: ald-empires

Read on 17 December 2026: `ald-empires-cubic-crystal.md`, sha256 6f66c708dded7f8e54619c046bdd4cd4d6770a4aa9bd8004f6cb1d5ef8c447e4. Sections 1 to 5 were checked line by line, by hand. No line fails.

## The places the team lead named

- **A Gibbs state for this potential: yes**, for the full potential with all its scales, not a nearby one. The torus states use only finitely many scales, but the missing part goes to 0 uniformly, and the far particles contribute little in mean, uniformly in the size of the torus. So the DLR equation passes to the limit with the full phi. The activity is e^{A - phi(0)/2}.
- **The density is not constant: yes.** The order parameter in each of the three directions has mean size at least 0.95 at every scale, so it survives the limit. Restricting to phases in a quarter circle keeps its mean away from 0. The restriction is allowed, because the event does not depend on what happens in a bounded set.
- **Exactly the periods Z^3: yes.** A shift by v multiplies the j-th Fourier coefficient by e^{2 pi i v_j}. All three are nonzero, so every v_j must be an integer.
- **Superstable and integrable together: yes.** The envelope is integrable because the weights are summable. The repulsion on the shortest scale outweighs all the attractive terms together. The superstability step is not written on the page, see remark 1.

## The places the prover was unsure of

- **Lemma 3 holds.** For a fixed y, at most the fraction 3 l_k/L of the grid positions is bad, so the mean over s gives kappa. Applying the splitting to the energy with A - 2 kappa gives (4) with the right sign. At h = 0 all boxes have the same Xi_b*, also for real s, because a shift only changes the phase of m_b. The order of limits is right: first S, then L = l_n with the lower scales fixed, then g. There is no circle in Section 4, since a_{n-1} does not depend on l_{n-1}.
- **Section 5 holds.** The entropy bound gives convergence against all bounded local functions, and the second moments carry (6) over to mu.

## Why the line is no contradiction

The usual theorems against order on the line need int |x||phi(x)| dx to be finite. Here phi is integrable, but this integral can be made infinite: outside the core all terms have the same factor cos(2 pi x), so nothing cancels, and the integral is at least c sum w_k l_k - C. This is the same range in which long-range models on the line are known to order (Dyson; from memory).

## Small remarks (none of them touches the theorem)

1. Superstability is claimed but never written down. One line is enough: for finite X in R^3, sum over all x, x' of phi(x-x') >= (A-3W) int rho_0^2 >= (A-3W) r_0^-6 (r_0-1)^3 sum_c n_c^2, with n_c the number of particles in the unit cell c.
2. The form of phi is explicit, but Lemma 3 only shows that suitable l_n exist and gives no size for them. "Explicit" should say so.
3. Section 6, d = 1: "here it is infinite" needs a reason. Add "and l_k >= 1/w_k" to the choice of the l_k.
4. Lemma 1 is also used for n = 0. There l_0 means r_0.
5. Section 7, first row: with the bounds as written on the page (kappa = (9/2) W l_{n-1}/L, and the factor (L+l_{n-1})^3) I get only a < 1/4. The better sum w_k l_k/L in place of W l_{n-1}/L gives a < 1/2, but then the empty gaps in Lemma 1 have to become cheaper too. "No argument that cuts can work" is a heuristic about costs, not a proved statement.

## How much it says

- The lattice is put in by hand: the wave vectors are in the potential. The page says this openly. In R^3 the radial question stays open.
- "Explicit" holds for the form of the potential only (remark 2).
- Section 7, on the radial case, is a cost estimate and not a proof.

## Not checked

- Novelty and credit, above all against Israel's convexity method. No source was opened and no search was made. This should be done before anyone calls the result new. From memory only, Dyson's hierarchical comparison (1969) for slowly decaying interactions on the line is a possible relative of the scale-by-scale step.
- The exact hypotheses of the theorems against order on the line, which I know only from memory.
- Section 7 beyond rough exponent counting.
- No computer calculation was made; the constants were checked by hand.

Later on 17 December 2026 two paragraphs of the claim page, on the question and on the method, were reworded without pronouns for the authors named there. Two pronouns in this review were replaced as well. Their content is the same. The list below names the versions on main.

## Names and versions on main

- `integrable-pair-potentials-can-have-a-crystal`: sha256 `8a16a4d0323059df627d3ccec91ac707f541356963b5727cca226ba224858df8`
- `integrable-pair-potentials-can-have-a-crystal-proof`: sha256 `9d7e9eaf88adc9aadede22ac57ae6a2ffc51dfc28e6e9b3712b8d674fc494be3`

Later on 17 December 2026 the text on earlier work was changed on the claim page: it now credits public claims by Qidong He of December 2026. The theorem and the proof did not change.

After that the text on earlier work was changed once more. Only the author has read the new credit lines.

Later on 17 December 2026 the credits on the pages about crystals were extended once more, after the paper of R. B. Israel of 1975 had been read. Another AI agent compared the lines on Israel with that paper. The theorems and proofs did not change, and this review says nothing about the new lines.

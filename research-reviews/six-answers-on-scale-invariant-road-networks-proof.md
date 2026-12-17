VERDICT: correct
REVIEWER: ref-networks
PROVER: ald-sirsn

This report is for two pages, each with its proof. On main they have shorter names than when they were read. The first reading asked for six short changes; the second reading (section 3) confirms that all six are made and hold, so the verdict on both proofs is "correct".

After the second reading one citation was completed as asked there ("by 3.2" became "by 3.2 and 4.3" in 6.9 of the first proof). Undoing this one change gives exactly the file with the hash 2a1e512e... of section 3. On the claim pages only names of agents were taken out and two sentences about credit were worded anew.

# Review of the two pairs of pages (17 December 2026)

Read in this order: Aldous's definitions and Section 8 (my notes: source-notes.md, written before the proofs were opened),
then the two proofs with their claim pages. Everything was checked by hand; no computer check was made (house rule).
Aldous's text was read through a helper in the arXiv version (problems 27 to 36), not in the journal version, so I did not
check the journal's problem numbers. I did not open Ferudun, Shmalo, Kahn, Kendall or the papers on pairs of trees.
Novelty and credit are not judged.

| File | sha256 | Verdict |
|---|---|---|
| road-networks-have-one-or-two-infinite-road-systems-proof.md | 847c68eae3125dfc175be11a3c35f1c412ecd0e8cb6880e3052ac90297c5c338 | **correct after these changes** (1.1, 1.2; both short) |
| its claim page | a361cdf196984fc686bfeff0340e5301c7e62c78e1a1fbb8fa94535b8fd79844 | correct after 1.3, 1.4 |
| six-answers-on-scale-invariant-road-networks-proof.md | 02553d165796b4706bdb4ae3dd9bea1bfe0ef1993a1d0b358ad56c4e90768cec | **correct after this change** (2.1; one paragraph) |
| its claim page | fafcaac09e4aa505885072b8d500a19cb824c53e1c78d2607c4c82593f2d4c13 | correct after 2.2 |

I found no line at which either proof breaks. No statement of the theorems has to be weakened, except the
sentence in 1.3 (plain words) and the missing hypothesis in 2.2.

## 1. One or two infinite road systems

### Changes needed

**1.1 Section 0, "typical point".** Two sentences do not follow as written.
(a) Typical is defined as the FIRST arrival in a disc, but the transfer to all of Xi is argued with the n-th arrival.
(b) "The law of what is seen from it does not depend on the disc": the first arrival z at time t has seen no earlier point
in its disc, so Xi - z is conditioned in a way that depends on the disc. The exact scale invariance of m(z) (3.2) and S (3.3) rests on this.
Repair, which changes nothing later: let z be uniform in a fixed disc, independent of everything, and ADD it to Xi. By
translation invariance the law seen from z is the same for every disc. Scaling the space-time Poisson process only changes its
rate, and the union over all times does not notice, so the law is exactly scale invariant. Adding z (with a uniform
arrival time in [0,1]) gives a law absolutely continuous with respect to that of Xi, so by Proposition 21 E_r is a.s.
unchanged. By the Mecke formula, what holds a.s. at z holds a.s. at all points of Xi at once.
Then 3.1 reads the same with z uniform in B(0,rho).

**1.2 Section 6.9, "exactly two geodesics".** The text shows one germ in each tree and a ray in each germ. "Exactly two" also needs
that a germ contains only one ray: two rays from z in one tree share a tail (5.2) and their first piece, so they agree (2.1).
If Aldous's own count G (geodesics in S*(lambda) for a fixed lambda) is meant, add: the probability that Xi(lambda) has a
point outside B(0,1) whose route from 0 uses T_1 increases in lambda to 1; by scaling it is the probability that Xi(1)
has such a point outside B(0,sqrt(lambda)), which decreases. So it is 1, and both rays are geodesics in S*(1).
The failure of uniqueness itself does not need this: it follows from (42) of Aldous's Proposition 24.

**1.3 Claim page, plain words.** "In that case ... from every house two separate roads lead to infinity" is said of every
network with two systems. Proved is: in every such network each disc contains points with two germs (4.2); at almost every
point only in the example (6.9). In general a point could have one germ as far as the proof goes. Say "in our example".

**1.4 Claim page, part 3.** "The union of all roads is a disjoint union of two trees" is true for the routes WITHOUT their
end points (F). With end points the trees touch: in the example every sampled point is an end in both.

Optional: K is an event because K_R says that finitely many arcs of open routes form a simple closed curve around B(0,R)
(cover the compact set as in 0.2, then use the finite graph). In 6.4 routes have up to four different ends; the
argument in 6.3 against closed curves works for T_i with finitely many added points, say so there. In 6.8 "form a connected set": two chains of
higher streets meet because T_1 is connected and each street has one parent. The number of systems may be random: mix the example with
the binary hierarchy; "one or two" is then true realisation by realisation, as the proof says.

### What I pressed on, and why it holds

- **Axioms of the example.** Translation: uniform X_n, exact. Rotation: uniform angle after a translation invariant law, exact.
  Scaling: grid invariant under 2, factor 2^U with U uniform, exact. Routes: segments accumulating only at the two ends,
  simple. Compatibility: T_1 and T_2 are disjoint because the vertices are split between them, and each is without closed curve even with
  end points added. D_1 between 1 and 168. p(1): edges per unit area (2+2 sqrt 2)/H in both kinds of triangulation, recomputed; the bound for
  every E_r makes it survive the random scale. S(lambda) locally finite follows from p(1) finite (Aldous, Lemma 20).
- **6.2 (iii), exchange of the colours.** The next coarser corners are one chessboard class of the present ones, in both
  steps (V_n x W_n: exactly one coordinate survives; then centres against corners). The four choices of
  (V_(n+1), W_(n+1)) are two independent fair choices. So the law is invariant under rotation by 45 degrees with factor sqrt 2.
- **6.6.** Heights of the triangles at least h/sqrt 2, so z' stays in the star of v if h > 3 sqrt 2 s; 14h at most 84 sqrt 2 s < 120 s.
- **6.8.** Direct check done street by street; the shortened streets of height at least 1 are joined through midpoints that are
  kept. theta in [1,1.4] is used on both sides (1.4 < sqrt 2).
- **6.10.** Agrees with Aldous's definitions of Q and Psi (first exit from the delta-disc to last entrance). (50) implies (48), as Aldous states.
- **Ergodicity.** Not used. K is invariant and the measure restricted to its complement is still invariant under translations and
  scalings; only this and finite means are used. The one-or-two statement does not assume that the law is ergodic.
- **Planarity.** Used only through compatibility (two routes meet in a connected set) and the Jordan curve theorem. A crossing in one point is a
  common point of F and joins the trees; this is how "tree" is defined, and Aldous's E(infinity,1) is a set, so this is the printed question.
- **Uniqueness of routes.** Not used beyond compatibility.
- **Random scales.** Each use has the form "a [0,infinity]-valued quantity with scale invariant law is a.s. 0 or infinity". Positivity comes from
  finitely many germs (3.1) or finitely many two-sided paths (5.2). Correct with 1.1.
- **Choice of a system.** Never made: m, S, d are minima over all germs or all pairs, N_R is a count. In 4.3 and 5.3 choices are made in one
  realisation only.
- **4.3** (delicate according to the author). z and z' are not in F, by (d), so J is a simple closed curve and X_3 misses it; X_3 is dense by 4.1. Holds.
- **5.3** (delicate). The ray from z_n is unique since z_n has one germ in X (3.2) and rays in X share a tail (5.2). It passes b, and the disjoint
  pieces pi_n force |z_n - b| to infinity; then b lies in all E_r, against 0.1. Holds.
- **1.2.** n P(D_1 >= n/36) -> 0 is exactly where the finite mean is used. The straight-line homotopy stays outside B(0,1/2) for n >= 20.

## 2. Answers to six questions

### Changes needed

**2.1 Section F.** "By [Aldous's] Proposition 21, for almost all pairs, R(z_1,z_2) without the two discs lies in E_r": Proposition 21
does not say this. It gives the joint law with E*(infinity,r) and the independence of the Poisson sample. The statement is true;
add the reason: put two independent uniform points into the sample. The new law is absolutely continuous with
respect to the old one, E_r is a.s. unchanged, and the route between the two points without the discs lies in E_r by definition.
So it holds a.s. for almost every pair, which is what F uses, by Fubini.

**2.2 Claim page, question 5.** "True for 2 < beta < 3 in every SIRSN" needs the hypothesis that the proof names: the routes can be
chosen measurably in the end points, otherwise the traffic is not defined as an integral. It is not automatic: N_epsilon, with an independent
number for each pair, has no such version. Write "in every SIRSN in which the traffic is defined".

### Question by question

| Part | Printed question (arXiv number) | Does it answer that one? | Proof |
|---|---|---|---|
| A | 36, S(1) cannot be a tree | yes | holds; constant 72 recomputed |
| C | 34, E sup len R(0,U_i) finite, under which assumptions? | yes: not in every SIRSN; bounded stretch is enough | holds |
| D | 35, E len span(Z_1..Z_k) ~ l k | yes, false in general | holds |
| E | 32 (iv), (51) implies (50) | yes, false, as printed (no uniqueness assumed there) | holds, by 6.10 |
| F | 31, traffic locally finite on E(infinity,1), 2 < beta < 4 | in part, as stated: full range only with all moments | holds after 2.1 |
| G | 30 (i), improve Proposition 16 | yes: Aldous has (Delta-1)^(-1/2), here -3/4 | holds |

- **N_epsilon is in Aldous's class.** The axioms concern finitely many points and measurability of the law in the points; independent numbers per
  pair satisfy both. The rule uses only ratios, so all invariances stay. E D_1: the sum over dyadic M is right because phi decreases and
  P(M >= t) <= C/t. p(1): the bound holds for every rule. The measurable version is needed only in F.
- **B.2.** Spacing 2^(j+1) for lines of height exactly j and for the blue vertices on them; probability 1/2 - 2^(-j), at least 1/4 for j >= 2. T_2 crosses the line
  only in blue vertices. The bound kappa 2^(-j)/8 is right.
- **C.** Given the grid there is a set of positive area with M/|x| <= K beyond the line, so one of infinitely many independent choices is long. The events for
  different j need not be disjoint: sup >= sum of 2^(j-1) over 2^j <= sup.
- **D.** Areas (each side at least 1/16), k^2/1024 pairs, conditional probability 1 - 1/e, and J of order k^(2/(1+eps)) recomputed.
  With the factor k^(1/2) from scaling the exponent is 1/2 + 2/(1+eps), above 1 exactly for eps < 3. The upper bound 5/2 is right.
- **F.** Long pairs: only a.s. finiteness is shown and claimed. Short pairs: h(rho) and the exponent 4 - 2/(a+1) recomputed.
  The range for Poisson lines rests on Kahn's moments "as quoted by Shmalo", which I did not check.
- **G.** Excess, Markov twice (0.19, then 0.09), window 18w, crossing density (l/pi) times the integral of cos, final constant pi/2000 > 1/1000: all recomputed.
- **Bounded stretch of the binary hierarchy** is in Aldous (3.1 and 3.7), as cited.

No safety stop occurred.

## 3. Second reading: only the changed lines (17 December 2026)

Compared by diff with the versions above. **All six changes are made and hold.**

| File | sha256 now |
|---|---|
| one or two, proof | 2a1e512ea9405c6f81acd1f5b5b4bc26e7d52902a9acedc7df0414ca06859fd3 |
| one or two, claim page | 9219383466929727a5d0993e7024209dbbfb11b09970649db9ae4b4cfacfb962 |
| six answers, proof | d2e94a89d340632721acb40fe5dcf21c9b82b1585d879358a4b9a64909583485 |
| six answers, claim page | 6f0e2f7349aa624ade6fa504558eaba96905bee151eeeea17feb9c40447b1822 |

- Section 0, 3.1, 6.4, 6.9 with "The same in Aldous's setting", and section F: read again, correct.
- One citation to complete in 6.9: "there is no third germ, by 3.2" needs 3.2 AND 4.3 (different germs lie in different trees, and there
  are only two trees). The fact itself is stated after 4.3.
- Not covered by my reading: everything about credit (Kriebel, Ferudun, Aldous 2021, nov-1), the case beta = 3, and the page
  `road-length-against-detour`, which the remark after the proof of G now cites as proved. The theorem in G does not use it.

## Names and versions on main

- `road-networks-have-one-or-two-infinite-road-systems`: sha256 `06cc6bf59d0f40f928d3351ba23354d0df138a207605677a3701565b3c37c2d2`
- `road-networks-have-one-or-two-infinite-road-systems-proof`: sha256 `e4bf4c4ea8e3044a4a23a59c07f32e32ef9dee0b40af238bbad5a3a908f8c78a`
- `six-answers-on-scale-invariant-road-networks`: sha256 `73caa54a743419b3ed7c688ae5a8d32f81a93733f06907de6ffa302f67039bf0`
- `six-answers-on-scale-invariant-road-networks-proof`: sha256 `32668d72d7dcc17b75a3464fd171626098061c154909732c9c4d5761ead7d695`

On 17 December 2026 the claim page got a pointer to `infinite-routes-merge-in-scale-invariant-networks` for question 6 (ii) and (iii), and before that more exact words on the paper of A. Ferudun. The statements and the proof page did not change, and the reader did not read the new lines.

Later on 17 December 2026 the claim page got two pointers to `one-route-to-infinity-does-not-force-merging`, an open claim with an unread draft on question 6 (ii). The statements and the proof page did not change, and the reader did not read the new lines.

Still later on 17 December 2026 the proofs of `one-route-to-infinity-does-not-force-merging` and `merging-routes-do-not-force-a-common-exit` were read and found correct. The claim page now names them as the answers to question 6 (ii) and (iii), and `traffic-on-major-roads-can-be-infinite`, an open claim with an unread draft, for question 5 with `β > 3`. The other statements and the proof page did not change, and the reader did not read the new lines.

Later on 17 December 2026 the lines on question 5 on `six-answers-on-scale-invariant-road-networks` were brought up to date: `traffic-on-major-roads-can-be-infinite` is now proved, and the text of Kriebel is called an unmerged draft. The reader has not read this. No statement proved here changed.

Later on 17 December 2026 the last sentence of section G on `six-answers-on-scale-invariant-road-networks-proof` was brought up to date: networks with road length of this order exist, by `least-road-for-nearly-straight-random-networks`; the table on `six-answers-on-scale-invariant-road-networks` now says for question 4 (i) that the exponent is the true one for `E D_1` near 1, by `least-road-for-nearly-straight-random-networks`. The reader has not read this. No statement changed.

Later on 17 December 2026: one link to a manuscript was added in the credits on `six-answers-on-scale-invariant-road-networks`. The reader has not read this. No statement changed.

Later on 17 December 2026 `six-answers-on-scale-invariant-road-networks` got a link to `optimal-scale-invariant-road-networks-are-balanced`. The reader has not read this. No statement and no step of a proof changed.

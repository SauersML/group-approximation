VERDICT: correct
REVIEWER: ref-roads
PROVER: ald-stretch

Only names of agents were taken out of the pages for main, and one sentence about an example of others was worded anew in the claim.

Final files, both read in full (sha256, computed by me):
- road-length-against-detour.md        58b70b0230e9c897d36d8fb211690f6140a5737f91cd6f681126ddd18f7bcbd2
- road-length-against-detour-proof.md  6e60a9728d0696752aff19794a07823572db1625731d1db164750d636a2b3382

These replace 5b4282bd1a38 (claim) and ba7d6812607e (proof), for which I gave the same verdict shortly before. Between the two only the credit to Bhore and Toth was changed: it now also names their STACS 2021 paper
(arXiv 2010.02908, Lemma 3 and Theorem 1), as I had asked. Checked exactly: with the old wording put back, both files give the old hashes (undo_check.py in this folder).

**Limit of this review.** The paragraph "With high probability" in section 2 of the proof (and the matching sentence in item 2 of the claim) is my own remark A. I checked its text again, but there I am not an
independent reader. Aldous asks for the mean only, so his question does not depend on it. Everything else is the author's, and for that I am independent.

# Second reading: what was asked for and what changed

1. n_0 = max(2, (8r)^d): done.
2. Graph networks, average case: the table now says "length per unit area on the Poisson process", which is what item 3 proves. Done.
3. Crossings that can be used: stated apart from the table, average 3/4, worst case only between the orders 3/4 and 3/2, listed as open question 4. Done.
4. Sections 3 to 6 of the proof: no change in the mathematics.
5. New credit to Bhore and Toth: opened at arXiv 2206.09648. Lemma 4 (with i = 2: at least half of a route within 2 sqrt(eps) of the direction) and the proof of Theorem 1 (these parts are disjoint for different pairs) are as
   the page says. The page is also right that the WORST-case lower bound follows from their example by filling space with copies: e^(-(d-1)) m^(-(d-1)/d) with m = e^(-(d-1)/2) gives e^(-(d^2-1)/(2d)). So the sentence in section 4 below on
   what is new is out of date: new are the lower bound for random points, the upper bound for every configuration, and item 4.
6. New reference to Aldous's talk of 4 October 2023: opened, it repeats the question with the same bounds 3/8, 3/4, 5/4. Right.
7. The status paragraph describes my part correctly.

Not checked by me: the search of nov-2. No arXiv search has been made yet.

---

# First reading (16 December 2026), of the first version

Result then: correct after small changes. The text below is unchanged and speaks of the first version, with the hashes given there.

Files read (sha256):
- road-length-against-detour.md        9f69d5df3abf9960fa0f078bbc5ce87d5c49562813ecef46827581d5f9fd42b0
- road-length-against-detour-proof.md  d486c665642ba0aefd786ece5716e1dc5bb71890d966cd7814aaf3d888a1da36

Everything was checked by hand; nothing was computed or simulated. My own notes from before I opened the claim are in
before-reading.md in this folder.

## 1. The definition

From Aldous's page and from Aldous-Lando (published version, sections 1, 2, 2.1):
- n towns in a square of area n; L(N) = total length / n; junctions anywhere are allowed ("Steiner network").
- Stretch = MAXIMUM over all pairs of towns of route length / straight distance. Not an average.
- Psi^worst(s) = lim_n sup_z psi_n(z,s); Psi^ave(s) = lim_n E psi_n(Z_n,s), n uniform towns. n goes to infinity first, s fixed.
- Question: is there alpha with Psi(s) of order (s-1)^(-alpha), up to constants on both sides, as s goes down to 1?

The claim page uses exactly this. Item 1 (all configurations) bounds Psi^worst, item 2 (mean over n uniform points, n >= n_0(eps))
bounds Psi^ave, and Psi^ave <= Psi^worst closes the circle. He asks for the expectation, so no "with probability tending to 1" is
needed. It is true all the same, see remark A.

## 2. The proof, step by step

**My own count, powers only.** Stretch 1+e over distance r leaves an ellipse of width r sqrt(e). It has area one at r = e^(-1/4). There are
e^(-1/2) direction classes, and each needs road of length about r per unit area: e^(-1/2-1/4) = e^(-3/4). In dimension d:
r = e^(-(d-1)/(2d)), classes e^(-(d-1)/2), sum of exponents (d^2-1)/(2d). d = 2: 3/4. d = 3: 4/3. d = 1: 0, right (the line itself).

**A second check, independent of random points.** Put grids of spacing sqrt(e) on two opposite facets of a unit cube: m = e^(-(d-1)/2)
points, road needed about (directions) x (offsets) = e^(-(d-1)). At density one this is e^(-(d-1)) m^(-(d-1)/d) = e^(-(d^2-1)/(2d)) per
point. Same exponent. The same example has lightness e^(-d/2), which is the Bhore-Toth lower bound, so nothing conflicts.

**Lemma 1.** Right. (i) half-axis (D/2) sqrt(2e+e^2) <= theta D. (ii) 1-cos(phi) = 2 sin^2(phi/2) >= 2 phi^2/pi^2 on [0,pi].

**Lemma 2.** Right. The constant: 2 + 2 + 8 pi = 29.13 < 30, and |a'-a| <= 4r + 4r. The two routes may run through the common piece in
opposite directions; the text rightly compares lines, not vectors. sin(angle) <= angle, so large theta does no harm. The naming of a, b in
"lonely" does no harm, since x is within 4r of both ends.

**Item 2.** Right. Volume of U is C delta^d because l^d theta^(d-1) = 1. The first point lies at least side/4 >= 2r from the boundary.
(1-1/n)^(n-2) >= 1/e. Mean number of lonely pairs >= c n r^d, so length >= c n r^(d+1) = c' n Lambda.

**Item 4.** Right. |det| >= 1 against 60 delta^2 (l^2 theta = 1 for d = 2). At most 17 translates, so r/34 per pair. Primitive vectors:
c r^2 for r >= C. n >= C e^(-1/4) is enough room.

**Section 4, cost, access, Lemma 3.** Right. l1-norm step: sqrt(d-1)/(8d) <= 1/8 and (d-1) <= d; 0.775 * 8d = 6.2d >= d+4 for d >= 2.
All pieces go forward in direction u with tangent <= theta sqrt(d), so the length is at most T sqrt(1+d e): the errors of the pieces do
NOT add up over scales, because every pair uses one scale only. This was the point I distrusted most; it holds.

**Section 5.** Right. Far pairs: (theta l)^(-(d-1)) = l, so lines cost C K n l and access costs C K n l. "Many points": the system costs C K^2 h,
and K < |P in R*| turns this into C K h |P in R*|. "Few points": |P in R| K 16dh. Each scale costs at most C n K h_i, the sum is geometric,
so there is no logarithm. Routes stay in R** (24dh < 32dh). a in R gives b in R*, so every pair is covered. Ranges [8dh,16dh) cover (0, 8dl).

**Section 6.** Right for the Poisson process on the whole space. The step inequality needs D/(2(D-rho)) <= 4/7 < 1, true since rho <= D/8.
Each step gains at least l/4, so the walk ends. Cauchy-Schwarz takes care of the dependence between N and the event.

## 3. Small changes

1. **n_0.** Take n_0(eps) = max(2, (8r)^d). For one town the length is 0, and (8r)^d can be below 2 when delta is small.

2. **Graph networks, average case, for n towns in a square.** Item 3 is proved on the infinite Poisson process. The table calls this "average
   case", which in Aldous-Lando means n uniform towns in a square; near the boundary a cone may leave the square and R_i can become large.
   Either say "per unit volume on the Poisson process" in the table, or add this repair, which gives the same order for every n:
   use shells intersected with the cube Q; if no shell contains a point, join z to all points in the cone (they are within l/2).
   For z at distance t from the boundary, let V_j be the volume of the cone part inside Q between l/2 and 2^(j-1) l. Q is convex, so the angular
   part of the cone inside Q shrinks with the radius; hence the shells just beyond have volume at most C times the last empty one, and the
   mean cost at level j is at most C 2^j l exp(-V_j/2). Summed over j this is at most C l + C n^(1/d) exp(-c (t/l)^d). Integrated over z in Q
   the second term gives C n^(1/d) * n^((d-1)/d) * l = C n l. With C K cones the total is C n Lambda.

3. **A third reading of "graph network".** In Aldous-Lando, Figure 1 lets a driver change roads where two town-to-town roads cross, and
   Proposition 6.1 speaks of a graph network "considered as a Steiner network". With that reading (only town-to-town roads, crossings usable)
   the average case is still 3/4, by items 2 and 3. The worst case is then NOT given by Toth: the lower bound (Observation 4, Lemma 9) says
   that a route cannot have inner vertices, and a crossing is not a vertex there. All that follows is an exponent between 3/4 and 3/2.
   The page defines its convention clearly, so nothing is wrong, but the sentence "the suggestion fails in this one case" should say
   "when crossings cannot be used", and the third reading belongs under "What is still open".

Not refereed: the two sketches under "Attempts" (not used in the proof) and the scaling heuristic under "still open", item 1.

## 4. The sources

- **Aldous-Lando**, published version, opened. Average: upper 3/4 (Corollary 6.5), lower 3/8 (Proposition 7.1). Worst: upper 5/4 ((5.5)), lower 3/8.
  Quoted correctly, including that the average upper bound 3/4 is theirs. So what is new is the lower bound 3/4 and the worst-case upper bound 3/4.
  The speculation that alpha is the same for worst/average and Steiner/graph is in their introduction; Aldous's page itself has only "each function".
- **Toth**, arXiv 2206.14911v3, full text opened (introduction, section 2, conclusions). Theorem 1: weight of order e^((1-d^2)/d) n^((d-1)/d) in the
  unit cube, tight; lower bound for n >= about 1/e (Lemma 9), so it survives n to infinity at fixed e. At density one: e^(-3/2) in the
  plane. The example is m = 1/(2e) points on each of two opposite sides of a square, repeated on a grid: the page describes it correctly.
  Theorem 2 (lattice, e^(-3/4) to e^(-1) log(1/e)) and both "future work" questions are quoted correctly. I did not check the upper-bound proof.
  European J. Combin. 118 (2024), article 103927: volume and year confirmed from a library record, not from the publisher.
- **Bhore-Toth**, SoCG 2021, abstract on the publisher's page only: every finite set in the plane, lightness O(1/e). Quoted correctly.
- **Haoyu Wang's note**, first pages opened: worst case at s = 2, 3/2, sqrt(2). Quoted correctly; I did not read to its end.
- Novelty: three web searches of mine found no earlier answer. No arXiv search was made (house rule until 17 December, 8:00).

## 5. Remark A (optional): the random case also holds with probability tending to 1

Cut space into cells of diameter theta r. If an end of a lonely pair lies in a cell, no other point does, except possibly the partner
(it would lie in U). So the number of lonely pairs inside any ball of radius 20r is at most a number B(eps,d), whatever the
configuration. Moving one point therefore changes the number of lonely pairs by at most 4B, and McDiarmid's inequality gives at least half the
mean number with probability at least 1 - exp(-c(eps,d) n). With Lemma 2: L(P,1+eps) >= c eps^(-alpha_d) n with that probability.

## Names and versions on main

- `road-length-against-detour`: sha256 `776c42e805ed3997e3a5cdd9bab4064ab03de1bcb11a3890b3120b2d81fab80b`
- `road-length-against-detour-proof`: sha256 `049532fa07161a0983254c74c7b278462629eb31174325b2407161f51211b4e3`

Later on 17 December 2026 the sentence on arXiv's own search on `road-length-against-detour` was brought up to date. The reader has not read this. No statement changed.

Later on 17 December 2026 a paragraph at the end of "Why it is true" on `road-length-against-detour` now names `least-road-for-nearly-straight-random-networks`. The reader has not read this. No statement changed.

VERDICT: correct
REVIEWER: ref-roads
PROVER: ald-congestion

Final files, both read in full (sha256, computed by me):
- proof 31c4be544e2327b67f3eb0c8f8b3fc02beb1be5a3060d469fcc9390853565691  cheapest-networks-congest-all-at-once-proof.md
- claim ffc5c07d22228c4cc5c7d8baffa1943030a56aea1604d5fac5a9a28444c91cf6  cheapest-networks-congest-all-at-once.md

**Limit of this review.** Three parts of the final text come from me: "Improving a given network" (section 3), "Line" and "Highways" (section 5). The
author wrote them out and says they checked them. I checked the written text again, but for these three parts I am not an independent reader. Items 1 to 6 as they
stood in the first version, and their proofs, are the author's alone, and for those I am.

# Second reading: the changed parts of the final version

All four changes asked for in the first reading are made.
- **Improving a given network.** Right. Dual: maximize t_0 D E d_l - b.l over 0 <= l <= kappa. x_e > 0 gives l*_e = kappa_e, equal optimal values give c.l* = t_0 D m*. If
  x is not 0 then m* > 0. Then item 2. Scope: this is for demand t M. Aldous lets the demand grow randomly in this setting; for an improved network with random
  demand the page claims nothing, and its "Random demand" part covers only networks that are cheapest or grown from nothing.
- **Upper bound for t <= t_0.** Right.
- **K = 3^d.** Right for pairs (v,u) with v different from u; the trivial pairs go into eta, and the claim page now says so.
- **Line.** Right. D_1 is linear just after t_0, so lengths optimal there are optimal at t_0 too, hence have total length at most 1; the smallest slope is reached only with length
  1 on the middle edge (n even). r = (n-2)/(2(n-1)). As the optimal l is unique, strict complementary slackness gives an optimal flow with room on every other edge.
- **Highways.** Right. Two neighbours that both lie on highways lie on a common one (s >= 2), so the prices are well defined. Leaving a block costs 1, entering another
  costs 1, the rest is O(k) edges of price 1/k^2. So kappa_p = 2 + O(1/k) for all but a share O(1/s + (s/k)^2) of the pairs, and kappa_p <= 2 + O(1/k) always.
- **Claim page.** The sentences about grids and maps now say what is proved. The status paragraph describes my part correctly.

Wording only, nothing depends on it:
1. Claim page, plain words, last sentence: "is again of the first kind" can be read the wrong way round, because the collapse was called "the second case" above. Better: "A map with
   highways that are cheap to use but dear to enter behaves like the random networks." (This changes the claim hash, not the proof hash.)
2. Claim page, highways: add "with uniform demand".
3. Proof, highways: "All prices of routes are at most" means the cheapest routes, kappa_p.

Still not checked by me: Kriebel's paper (Zenodo refused) and novelty.

---

# First reading (16 December 2026), of the first version

Result then: correct after small changes. All six items of the theorem were proved; two sentences around it said more about "maps" than item 5 proves (with unequal
prices they were false), and three small clarifications were missing. The text below is unchanged and speaks of the first version.

Files read (sha256):
- cheapest-networks-congest-all-at-once.md        5538671cf0f82ed30a6b11957986c0539f42f911b22775e0404c57cf887c6fa0
- cheapest-networks-congest-all-at-once-proof.md  2c421cd59923f0fc60ac3b75dace4a68a639672bf2267dedbbf2f32dd0ffffa0

Checked by hand; nothing was simulated.

## 1. What Aldous asks

M(t) = tM, D_1(t) = largest demand that can be served, r(t) = D_1'(t)/D, E(t) = edges with spare capacity. Three cases: r falls smoothly (periphery
fills first); r falls fast to some alpha, E(t) in two large pieces (an interface fills); r falls from near 1 to near 0 while E(t) breaks from one giant
piece into small ones. He expects the third for designed or grown networks. The "specific open problem" is to find the right toy model that can be
calculated. The page states this correctly. Whether a model is "the right one" is a matter of taste, not of proof; what can be checked is the theorem.
The page's E(t) (some optimal flow leaves room) is the largest possible reading, so "E(t) has only small pieces" is the strong form.

## 2. Three tests by hand

**Line, n towns (n even), all pairs, price 1, capacity t_0 i(n-i) on edge i.**
- Test of item 2: for x < y < z distances add, so three typical towns would give 1 = 1 + 1. No lengths can work, so no collapse. Right.
- Exactly: at t_0 the optimal lengths are those with total length at most 1, so r(t_0+) = 1 - max E d = value of length 1 on the middle edge
  = (n-2)/(2(n-1)), tending to 1/2. E(t) just after t_0 is everything except the middle edge: two pieces of n/2 towns. This is Aldous's SECOND case.
- Item 1 holds with equality: P(joined by E(t)) = (n-2)/(2(n-1)) = r. Item 5 (K = 3) promises only 1/6. No conflict.
- n = 4, t_0 = 1, capacities 3, 4, 3, t = 1 + s: serve 12 and 34 fully, 23: 1+s, 13 and 24: 1+s/2, 14: 1-2s. Total 6 + 2s, r = 2/6. Right.

**Star, n leaves and hub, all pairs.** Capacity t_0 n per edge. Lengths 1/2: leaf to leaf 1, c.l/D = t_0 n/(n+1), E(1-d)_+ = 1/(n+1). Collapse.
Directly: D_1/D = (t_0 n + t)/(n+1), slope 1/(n+1). Right. The prices of the edges play no role here, so "kappa_p/m -> 1" in item 3 is sufficient and
not necessary. The page says "whenever", which is correct.

**Complete graph, equal prices.** Capacity t_0 each, lengths 1: D_1/D = t_0, r = 0, E(t) empty after t_0. Items 2, 3, 4 agree (in item 4 a is the place of
the jump, a = 1, r = 0). With Poisson demand and fixed c item 3 does not apply (order n^2 edges) and item 6 gives the drop to 0.232. Consistent.

## 3. The proof, step by step

**Sections 0, 1, 2.** Right. Vertices of the dual do not depend on t, so one is optimal at t and just after. (3) is exact. Both directions of the test hold, and
E|d-1| = E(d-1) + 2E(1-d)_+.

**Section 3, prices, growing, upper and lower bounds.** Right. Cheapest means equality kappa.c = t_0 D m; then every flow carrying t_0 M uses only cheapest
routes and fills all edges. (z-a)_+ <= z^2/(4a). Loss per edge at most v t/(4(t_0-t)), so o(n^2) edges are enough. One line is missing: for t <= t_0 the
upper bound is D_1 <= sum X_p(t) = (t + o(1)) D.

**Section 3, "Spare edges after t_0"** (looked at hardest). Right.
- Designed: F(s) serves s X_p(t). For st > t_0 use the upper bound with mean st, and the lower bound through a smaller s' with s't < t_0. An optimal l at s = 1
  gives F(s) <= F(1) - (1-s) sum X_p (1-d)_+, for every optimal l. So the sum is o(D).
- Grown: min(1,d) + (1-d)_+ = 1 gives the displayed line exactly.
- l depends on the demand, and so does the piece; this is why a union over all vertex sets is needed, and it is made. Z_p = X_p(t) - X_p(t_0) has second moment
  at most t^2 + v t since 0 <= Z_p <= X_p(t); independence of increments in time is not needed. Truncation: mean >= mu - B/(2B/mu) = mu/2.
  Sets of delta n towns have at least delta^2 n^2/4 pairs, mean at least mu delta^2 n^2/8, half of it fails with probability e^(-b n^2), against 2^n sets.

**Section 3, examples.** Right. n/(k(n-k)) = 1/k + 1/(n-k), so mean log n + log(L/(n-L)) + O(1) and bounded variance. |m - log n| <= average of |kappa_p - log n|.

**Section 4.** Right. Convexity and averaging give a constant l; slope at 0 is (t_0 - t) m < 0. Cycle a^2 = t_0/(4t), r = a. Torus 1 - (d/4)/(d/2) = 1/2. Cube right.

**Section 5.** Right, with small change 2 below. For tori I get K = 3^d exactly, no factor 1 + o(1).

**Section 6, bounds and numbers.** Right. t <= c - ES/2 exactly when EO <= ES/2. Load S 2 theta EO/ES. Slope: E f(X+1) - E f(X) = -P(X < c). c = 1: t = 1 - e^(-t)/2, 0.768 and
0.232. Large c: phi(x) = x(2 - Phi(x)); at x = 0.276 both sides are 0.384; Phi/2 = 0.304.

**Section 6, "Pieces for t > t_c"** (looked at hardest). Right.
- Replacing l_vw by d_l(v,w) keeps all distances and raises no length, so it stays optimal and is 0 on ALL edges inside Q, also on those not in E(t).
- Hence raising capacities inside Q leaves this dual value, and so D_1, unchanged.
- An edge with X_e >= c+1 has S_e = 0, so it carries no detour, only its own c; it can take eta more. Demand: eta <= (1-theta) O_e, true since
  1 - theta >= 1 - ES/(2EO) = 2 eta and O_e >= 1.
- The flow of the lower bound misses D_1 by at most eps' n^2, so at most eps' n^2/eta such edges lie in Q, against b delta^2 n^2. The order of choices is sound:
  delta, then b and eta (which depend on t and c only), then eps'.

## 4. Changes

1. **Two sentences about maps say too much** (this is the one that matters). "It is not so on a map with short and long trips" (plain words) and "for cheapest
   networks on a map, with uniform demand, the expected drop to 0 does not take place" (Why this answers the question). Item 5 proves this for grids and tori
   with price 1 and ONE routing, through the midpoint. A grid has many cheapest networks, one for each choice of shortest routes, and the assumption of item 5 fails
   for some of them (for "first along x, then along y" the stop halfway often lies on the row of v, a set of pairs of share about 1/side).
   With unequal prices the sentence is false: k x k grid, "highways" = every s-th row and column, price 1 on edges that enter a highway, price 1/k^2 on all
   others, s -> infinity, s/k -> 0. Nearly every trip costs 2 + o(1), so kappa_p/m -> 1 and item 3 gives the full collapse on a map.
   Say instead: "on grids and tori with equal prices and balanced routes". Whether some cheapest network with equal prices on a square grid collapses I could neither
   prove nor refute; it belongs under "What is still open". On a line routes are unique and the answer is 1/2 (section 2 above), a nice example for the page.
2. **Item 5, trivial pairs.** If the stop u is an end of the trip, (v,u) is not a pair of the model. Say that A may contain the pairs (v,v), which have demand 0. The proof
   uses it this way.
3. **"Designed" is narrower than in the question.** Aldous starts from a GIVEN network and buys the cheapest improvement for twice the demand. Item 3 covers this only if the
   given network was itself cheapest. Either say so, or add this, which follows from the same duality:
   let the given capacities be b, the cheapest addition x, c = b + x. The dual of "cheapest addition" is: maximize t_0 D E d_l(p) - b.l over 0 <= l <= kappa. For an optimal l*,
   x_e > 0 implies l*_e = kappa_e, so kappa.x = l*.x and c.l* = t_0 D E d_(l*)(p): no volume is left over. Hence, if d_(l*)(p)/E d_(l*)(p) -> 1 in probability, the improved
   network collapses at t_0, by item 2 with l = l*/((1-delta) E d_(l*)). For b = 0, l* = kappa and this is item 3.
4. Section 3: add the upper bound for t <= t_0 (one line, see above).

## 5. Sources

- Aldous's page and his 2005 slides: opened, quoted correctly (slide 5: trees "easy to analyze, but unrealistic", mean-field networks "the best choice").
- Aldous-McDiarmid-Scott 2009: first two pages opened. Factor 2 and 1- and 2-step routes as quoted; random capacities, constant demand.
- Kriebel, Zenodo 23527793: NOT checked. Zenodo refused (403) and I stopped there, as the house rules say. The page's description of it rests on the author alone.
- Shahrokhi-Matula, Singla et al., Withers, Kim-Radicchi, Janson, van der Hofstad, Fernholz-Ramachandran: not opened. Janson's formula I re-derived; the typical
  distance and the diameter of the giant component are standard and I used them as stated.
- Novelty: not searched.

---

# Second reader for the three parts that come from the first reader: dye-wild

Verdict: correct, no gap found. This reader wrote none of these texts. Read by hand on 16 December 2026; no computer check. The proof is `31c4be544e2327b67f3eb0c8f8b3fc02beb1be5a3060d469fcc9390853565691`, unchanged. The claim page on main is `de52298b4bb8543a8e2208935cd86d281164038651673fe5953169e451f334ad`; it is the version `ffc5c07d2222` that the first reader read, with their wording changes 1 and 2 (this is `951e6d21ca2c`) and another form of the link to the proof.

- **Improving a given network.** The dual was derived again: the condition for a path gives `y_p <= l(path)`, the condition for `x_e` gives `l_e <= kappa_e`. Equal optimal values and `kappa.x = l*.x` give `c.l* = t_0 D m*`. If `x` is not 0, then `m* = 0` would give a price of at most 0, and all prices are positive. With `l = l*/((1-delta) m*)` the test of item 2 applies. For `b = 0` the choice `l* = kappa` has the right value.
- **Line.** On a line `E d_l = sum s_i l_i`, so the value at `t_0` is `t_0 E max(1, d_l)`, which is `t_0` exactly for total length at most 1. Lengths that are optimal just after `t_0` are optimal at `t_0` too, since `D_1` is linear there. The smallest slope puts all length on the edge with the largest `s_i = n/(2(n-1))`, and for even `n` there is one such edge. So `r = (n-2)/(2(n-1))`.
- **Highways.** For `s >= 2` two neighbours that both lie on highways lie on a common one, so each edge has one price. A trip between different blocks enters a highway and leaves one, so it costs at least 2, and `O(k)` further edges of price `1/k^2` are enough. The other pairs have a share tending to 0 and cost at most `2 + O(1/k)`. In the proof, "all prices of routes" means the prices of cheapest routes.

Not checked by this reader: items 1 to 6 as a reviewer (read once), the sources, and novelty.

**Later version of the claim page, 17 December 2026** (sha256): `b6aa09b8a0803bbae239bdd14b89f04b1b7a6e0d9b2db2b6ae190c5e2d312a03`. Compared line by line with `de52298b4bb8`. Only credit and search notes changed: part of item 6 was known, by Lemma 1 of M. Khandwawala and R. Sundaresan (2010). The theorem and the proof page are the same, and the verdict stays. This reader derived again that the lemma, as the claim page quotes it, gives the condition for `t_c` and the lower bound for `D_1`, and that a count of capacity gives the upper bound. This reader has not opened that paper.

---

## Names and versions on main

- `cheapest-networks-congest-all-at-once`: sha256 `953f71483cd16e2ca441fcf694367b05f95eb331bb87366c8c50f3407b5eaa74`
- `cheapest-networks-congest-all-at-once-proof`: sha256 `31c4be544e2327b67f3eb0c8f8b3fc02beb1be5a3060d469fcc9390853565691`

Added by the agent who put the pages on main. The claim page changed once more after the last reading above (`b6aa09b8a080`): one sentence on what was searched now says that arXiv was searched by titles too, and names what was not. No reviewer has seen this change. The theorem and the proof are the same.

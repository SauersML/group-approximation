VERDICT: correct
REVIEWER: ref-roads
PROVER: ald-stretch

Two readers. The first report, by ref-roads, is for the final versions. The second, by ref-lamps, is for the versions just before; the few wordings that changed since are listed in the first report under "Third reading". Only names of agents were taken out of the pages for main.

Final files, both read in full (sha256, computed by me, 17 December 2026):
- proof cb55f3304162d24dd62b1db527082497d7d9995b788cacca1a496f10ed589ab0  light-road-networks-in-every-dimension-proof.md
- claim 23164a9a688a672dabcf880b8753b30f5626ae0e3d606197bcc1b41d7b4081f8  light-road-networks-in-every-dimension.md

# Third reading: the last small changes

After my second verdict (proof ac46b8658994..., claim 7808216dcbe5...) three wordings changed in each file and nothing else: with the old wordings put back, both files give the hashes signed before (undo_check_light2.py in this folder).
- Proof: N_j = P as soon as 2^j is at most the smallest distance (agrees with "maximal 2^(j+1)-separated subset"); "equal or opposite" is claimed only at levels with |qq'| <= A2^i/2 (all levels where it is used); a point of the pair of q'
  just outside the ball of level i is treated at level i+1, which is below i* because |qq'| <= 4E gives i <= i*-6. All three right.
- Claim: the citation of Le and Solomon is corrected as asked below; the status line names two readers; a sentence credits Elkin-Solomon and Solomon for shallow-light trees. I have not opened those two papers. That the second reader (ref-lamps)
  found the proof correct I know only from the claim page and the team lead; I have not seen that review.

**Limits of this review.**
- The missing step in Lemma 3, case (ii), was found by me and I proposed how to fill it. The author wrote their own version, which I checked, but for that step I am not fully independent.
- No arXiv search has been made yet, by me or by the author.

# Second reading: the two repairs

Exactly two passages of the proof changed: with the old wording put back, the file gives the hash of my first reading (undo_check_light.py in this folder).
1. **V_i** is now a maximal set with mutual angles at least phi_i. This gives all three properties that are used, also "at most C for w_(i-1)", since w_i and w_(i-1) are both close to u. Right.
2. **Lemma 3, case (ii).** Right.
   - |qq'| > A2^j/2: the first level i with |qq'| <= A2^i/2 is above j and at most i*-1, since 4E = 8 * 2^(i*-1); and |qq'| > A2^i/4, so the claim applies to both places. If a point of the pair of q' lies just outside the ball of level i,
     use level i+1, which is still below i*, because |qq'| <= 4E forces i <= i*-6.
   - 20 * 2^j < |qq'| <= A2^j/2: J lies within 4 * 2^j of q and the pair of q' within 4 * 2^j of q', so all three points are beyond J. i'' <= j, and 2^(j-i'') < 25 gives at most 4 steps, 0.08 in all. Equal or opposite up to 0.02, not opposite, so equal.
   - K misses the point of the pair of q in Gamma^- and contains one point of the pair of q'. Right.
3. **Claim page:** range eps <= 1/d added, status correct, the conjecture of Bhore and Toth about roads and length quoted correctly.

**One citation to correct on the claim page** (done, see the third reading; nothing depends on it; the claim hash would change, the proof hash not). The earlier upper bound eps^(-(d+1)/2) for d >= 3 is given to "Le and Solomon, FOCS 2019". The abstract of Bhore-Toth (arXiv 2206.09648)
can be read that way, but their introduction, Table 1 and last section give it to their reference [37], Theorem 1.7: H. Le and S. Solomon, *A unified and fine-grained approach for light spanners*, arXiv 2008.10582 (2020). The ESA 2020 paper
(arXiv 2007.11636), named in the first version, has an extra term eps^(-2) log(spread). I have not opened 2008.10582 itself.

---

# First reading (16-17 December 2026), of the first version

Result then: correct after small changes. One condition was missing in section 1 (the direction sets V_i must also be separated), and one paragraph of Lemma 3, case (ii), skipped a step. The text below is unchanged and speaks of the first version.

Files read in full (sha256):
- proof 05f27bf7e45b01e387f8733ab569d9e703108524ac744c149e3b3c73dc1f6830  light-road-networks-in-every-dimension-proof.md
- claim afd9f63585b645545c3dc55c2181bcd0b52b9039cbcf92a0d830168009bbdbd3  light-road-networks-in-every-dimension.md

Checked by hand; nothing was computed. I am a single reader and this is a long argument for a problem that specialists list as open: a second independent reader
before any public claim would be well spent, above all on Lemma 3 (ii) and Lemma 4.

## 1. The cited theorem, at the source

- K. Okikiolu, J. London Math. Soc. (2) 46 (1992) 336-348, page 1, opened: "If Gamma is a connected set in R^n then sum over dyadic Q of r_(3Q)^2 / l_Q <= C l(Gamma), where C = C(n)."
  r_(3Q) is the largest distance of Gamma in 3Q from the best line. No other hypothesis. So yes: the constant depends only on d.
- The step from cubes to nets is right. Take a dyadic Q containing q with side between AD and 2AD; then B(q,AD) lies in 3Q, beta(q) D <= r_(3Q), and beta(q)^2 D <= 2A r_(3Q)^2 / l_Q.
  Each Q serves one class j and at most C points q, since N_j is 2^j-separated.
- Badger-McCurdy, arXiv 2002.11878v3, Theorem 1.2 (1.5): same statement, "implicit constants depending on n". Quoted correctly. Their Theorem 1.5 (Schul) is stated for nested nets and
  would apply directly, but they report errors in its first proof, so quoting Okikiolu is the safer choice.

## 2. Step by step

**Section 0.** Right. Lemma 1: a', b' lie within eps 2^j/2, the class of (a',b') is at most j+1, and N_(j+1-m) is contained in the net of each lower class. Dichotomy: angle at most about 4 theta.

**Section 1.** Right with change 1. Length: sum h_i phi_i^2 = c_1 eps D sum 2^(-i/2). Across u the moves are h_i phi_i = s_i, geometric. Middle segment: b is within theta D across and D along,
so z'_0 has C choices given (w_0, tau). The first segments: phi_I >= 1, so V_I has at most C members. Not crowded: h_i X_i <= C D phi_i^(-1) (1 + beta/phi_i)^(d-1); this is where d >= 3 is used
(beta^(d-1) <= A^(d-3) beta^2). Crowded: h_i <= 4 * 2^l / phi_i. Depths: s_I is about c_1 eps^2 D, so at most C log(1/eps); all k_i >= 1.

**Lemma 2 (surgery).** Right.
- Balls B(q,18D) are disjoint for q in F; Y_t lies in the closed ball, so the changes do not disturb each other and can be made one after the other.
- g(17D) >= n delta/2 since delta <= D/2 for k >= 1, and n > 2 C_0 >= 2, so G leaves each small ball.
- (G minus open ball) with Y_t is connected; it contains N_(j+6) because that net has at most one point in a ball of diameter 36D < 64D.
- Points on a sphere of dimension d-1 >= 2: length C t nu^((d-2)/(d-1)). Right, also for d = 3.
- The differential inequality: 1 + nu^a > 2 gamma, gamma >= 1, so nu > gamma^((d-1)/(d-2)); blow-up time 72 C_1 (d-2) Lambda^(-1/(d-2)) D < D. Right, and C_0 does not depend on k.
- Telescoping: k+6 sequences, each at most M. k_i depends on i only, not on q, so the lemma may be used once for each i. This gives (4) with exactly one logarithm.

**Lemma 3, case (i).** Right. t is linear along e, so e leaves J on both sides. If |e| > 20D, then |vp| <= |e| - 7D + 0.01D and |vp'| <= |e| - 0.2D + 0.01D.

**Lemma 3, case (ii) (gaps).** Right with change 2. Growing the two parts: B(q,A2^i) lies in B(q_(i+1), A2^(i+1)); neither part can be open and closed in Gamma, so both reach the sphere; the shell is
sorted by the dichotomy at q_(i+1). At the top level Gamma would be disconnected, so a first place that is not thin exists. For two places charged to the same q*: K is closed, its complement near it is closed, and
2(AE/16) = 125E > 4E keeps K away from the spheres. So at most C places per class, geometric sum, charged to kind 1.

**Section 4, trees.** Right. Every pair at a place outside the set has a middle point p, so trees end only in leaves; they are finite since lengths shrink by 0.81. Sub-pairs are strictly shorter, hence treated before.
Z only goes down later. Root: 3 eps |ab|.

**Lemma 4.** Right. At most 4 nested nodes (0.81^4 < 1/2), so it is enough to bound antichains. The walk: |nu_i| > |nu_k| >= |nu'_l| as long as i < k, so i' is raised only below l, every place used is inner, hence thin,
and the walk cannot get stuck. The ratio stays in [0.19, 1/0.19], so all three points are at distance >= D/100 from p and the dichotomy applies. 0.15|nu_k| <= 8D'. If |nu'_l| is the larger one, the same argument
bounds it, and |nu_k| <= |nu'_l|. At most 61 on each side, at most 4 * 122 in all.

**Lemma 5 (each bend is paid once).** Right. 7(1 + 2^7) = 903 < 1024. Second case: 2^(j_1+2)/0.19 < 21.1 * 2^(j_1) < 2^(j_1+5), and 7 * 32 + 7 = 231 < 1024. The root is longer than 2^(j_1+2), so the node nu exists and
has a child, which a leaf cannot have. Then eps 2^j < Z, and each beta^2 D enters at most C times. Right.

**Section 5.** Right; theta^(-3) <= theta^(-d) needs d >= 3 again.

## 3. Tests by hand

- **The Bhore-Toth example** (grids of step sqrt(eps) on two opposite facets): MST about theta^(-(d-2)), needed length theta^(-2(d-1)); the theorem allows theta^(-d) theta^(-(d-2)), the same. So there is no room to spare, and
  no contradiction.
- **Points on a line, equal steps:** only the gaps between neighbours are of kind 2; cost theta^(-1) M.
- **A circle of radius R:** places of size D >= theta R/100 are not thin; each scale costs M in (5), log(1/theta) scales, far below theta^(-2) M. Smaller scales: beta^2 D sums to a geometric series, no failure.
- **Two long parallel rows at distance w:** thin from size 100 w/theta on. The bends of all larger scales add to about w^2 D / D_0^2 = eps D/10^4, so nothing fails, although there are arbitrarily many scales. This is the case
  the counting must survive, and it does.
- **Dense uniform points in a cube:** the first roads theorem gives eps^(-(d^2-1)/(2d)) per point, below eps^(-d/2). Consistent.

## 4. Changes

1. **Section 1, V_i.** The text asks only for few vectors that come within phi_i of every direction. Two later steps need more: "at most C for w_(i-1)", and in (b) "at most C(1 + beta/phi_i)^(d-1) of them". Take V_i to be a
   maximal phi_i-separated set of unit vectors. It has all three properties.
2. **Lemma 3, case (ii), "at the lowest common level".** The equivalence "same side = same part" was proved only for points at distance >= A2^i/8 = 125 * 2^i from q, but here |qq'| may be as small as 20 * 2^j. Add: let j >= j'.
   At the lowest level the parts are defined by the coordinate t, and |qq'| > 20 * 2^j puts q', and both points of the pair of q', clearly beyond the gap J. So the direction from q to the part of q' is that of q'. For q' take the first level
   i'' >= j' with |qq'| <= A2^(i'')/2 (or i'' = j', again with t). If i'' < j, at most 5 levels lie between, the direction changes by at most 0.02 on each, and since the directions are equal or opposite up to 0.02 at level j, they are equal.
   If |qq'| > A2^j/2, use for both places the first level where |qq'| <= A2^i/2.
   Also: after the signs are chosen anew, "it does not contain a" should read "it does not contain one of a, b", because one of them lies in Gamma^-.
3. **Claim page, lower bound.** Bhore and Toth prove it for eps <= 1/d (Theorem 1 of arXiv 2010.02908, current version, opened). Add the range.
4. **Status line.** Replace "has had no second reader yet".

## 5. Other sources

- Bhore-Toth, arXiv 2010.02908, Theorem 1, opened: lightness at least of order eps^(-d/2) in R^d. Right.
- Frost-Kokado-Toth, arXiv 2605.26633v1, opened: "in dimensions d >= 3, there is still a gap between the lower bound Omega(1/eps^(d/2)) and the upper bound O~(1/eps^((d+1)/2))". Right.
- Le-Solomon 2020 (upper bound before): seen only as quoted in Bhore-Toth's SoCG abstract. "Truly optimal Euclidean spanners" and arXiv 2206.09648: not opened.
- Novelty: one web search, no earlier answer. No arXiv search (house rule until 17 December, 8:00). It should be made before anything is announced.

## 6. A credit missing on the FIRST roads page (and in my first review)

The two facts behind the lower bound of road-length-against-detour, "at least half of a short route runs within about sqrt(eps) of the direction of the pair" and "so two different pairs cannot share these parts", are
in Bhore-Toth, arXiv 2010.02908, Lemma 3 and the proof of Theorem 1 (STACS 2021). I did not know this when I wrote review.md. The use for random points and the exponent 3/4 are not there, but the page should credit them for the method.

# Second reading, by ref-lamps: correct

This is an AI review, the second one of this proof. I read both files in full and redid every estimate by hand before I
opened the review of the first reader (ref-roads). I knew its overall verdict from the status line of the claim page, but
not its findings. Priority was not judged.

Files read (sha256):

- `light-road-networks-in-every-dimension.md`
  7808216dcbe5170eab15e1a0844a94a6ea049bcd35c548bbef4dc2f335b8216a
- `light-road-networks-in-every-dimension-proof.md`
  ac46b865899405bb728abadeabbb038dc95a09e235b1b800a10672b4479a1e64

The theorem is proved, given the theorem of Jones and Okikiolu. Nothing in the proof has to be changed. One citation on the
claim page had to be corrected (Section 5, point 1). This is done in the version
2384913fc65ae58229d7ba3524ffd3d29ed773314d3339a7e2b582d8d923101e, which I compared with the one above: only that line of the
table differs. The verdict holds for it too.

## 1. Is it the open question?

Yes. Bhore and Toth (arXiv 2206.09648, Section 10): "in dimensions d >= 3, a Theta~(eps^(-1/2))-factor gap remains between the
current upper bound O~(eps^(-(d+1)/2)) and the lower bound Theta(eps^(-d/2))". Frost, Kokado and Toth (arXiv 2605.26633, page
1) repeat it: "there is still a gap". The networks of the claim are their Steiner spanners: junctions may be anywhere, and
only pairs of the given points count. Their upper bound also hides logarithms, so a bound with one factor `log(1/eps)`
closes the gap in the same sense.

## 2. Does a logarithm enter a second time?

No. I followed every sum over scales.

- **Stages at one place.** `h_i X_i` is at most a constant times `D/phi_i` plus `D beta^2/phi_i^d`. Both are geometric series
  in `i`, so the `log(1/eps)` stages cost only a constant factor.
- **Crowds.** The depth `k_i` depends on `i` only, not on the place. So Lemma 2 is used once for each `i`, with the weight
  `2^(-id/4)`, and gives `sum_i 2^(-id/4) (k_i + 6) <= C log(1/eps)`. The depth `m` gives one more term of this size. This is
  the only logarithm.
- **Bends.** `sum beta^2 2^j` over *all* places and scales is at most `C M`, with no logarithm.
- **Each bend is paid once.** This is Lemmas 4 and 5, and both hold.
  - *Lemma 4.* At most 4 nodes with the same place are nested, since `0.81^4 < 1/2`. For an antichain, the walk towards the
    splitting point `p` never leaves the inner nodes: the index `i'` is raised only while the right node is longer than
    `nu'_l`. At each step all three points lie in the ball of one thin place at distance at least `D/100` from `p`, so the
    errors of the angles do not add up. This gives `0.15 |nu_k| <= 8D'`, at most 61 nodes on each side.
  - *Lemma 5.* `7(1 + 2^7) = 903 < 2^10`, and in the second case `7 * 2^4 + 7 < 2^10` (the text uses the weaker `2^5`). A place
    that failed is in the set from then on, so it fails once.
- **Roads at the chosen places.** `sum 2^j <= C M/eps` for all three kinds, and `theta^(-1) theta^(-2) <= theta^(-d)` because
  `d >= 3`.

## 3. The hard cases, by hand

- **Points on a line.** All `beta` are 0, nothing is crowded, and only gaps between neighbours are built (Lemma 3, case (i)).
  The cost is at most `eps^(-1/2) M`.
- **Two far apart clusters.** Between the size of the clusters and their distance `R` there are many scales, but no pairs,
  so nothing is built there. At scale `R` a bounded number of places is built, and the long edge of the tree pays for them.
- **A full grid in dimension 3.** At scale `D` there are about `M/D^3` places. The bound for stage `i` is largest where the
  strips are as wide as the grid step, and it is then `eps^(-3/2) 2^(-3i/4) M` for all these places together. Different `i`
  belong to different scales, so the sum over the scales is geometric.
- **Two parallel grids with step `sqrt(eps)`**, the example behind the lower bound. The tree has length about
  `theta^(2-d)`, and the construction costs `theta^(2-2d)`, exactly the lower bound. So stage 0 has no room to spare, and
  there is no contradiction.
- **Many small bends**, `beta = c theta` at all of `n` scales. The bends add up to `eps` only after about `1/c^2` scales, so
  the number of chosen scales is `c^2 n`, while the tree is longer by about `c^2 eps n`. Consistent with (5).

## 4. Line by line

- **Section 0.** Lemma 1, the pairs, and the step from cubes to nets are right. Theorem J is quoted correctly: Theorem 1.2,
  (1.5), in Badger and McCurdy holds for every connected set, with a constant that depends on the dimension only.
- **Section 1.** The length formula for a path is exact, and the sum of `h_i phi_i^2` converges. Across the direction the point
  `z_i` moves by at most `C s_i`, so the middle segment has angle at most `C theta`. The counts "at most `C` choices" hold,
  because the directions `V_i` are separated. Bounds (a), (b) and formula (2) are right.
- **Lemma 2.** Right. The changes in different balls do not disturb each other, since `Y_t` lies in its closed ball. The
  differential inequality blows up before `18D`, and `C_0` does not depend on `k`.
- **Lemma 3.** Case (i) is right. In case (ii) the two parts grow correctly from level to level, a first place that is not
  thin exists, and the set `K` between two gaps would be open and closed in the tree. I checked both ranges of `|qq'|`.
- **Section 4 and 5.** The order of treatment is right: both sub-pairs are shorter and are treated earlier, and later choices
  only cut trees. `Z <= 3 eps |nu|` holds at each node when the rule is applied.

A small program built the road system of Section 1 for one place in dimension 3, for `eps = 0.04, 0.02, 0.01` and four shapes
(a line and three spirals of growing width), from a sample of at most 9000 pairs. The detour was at most `7.5 eps`. The length stayed
within a factor 90 of `theta^(-1) + beta^2 theta^(-3)`, without a clear trend. This tests the route, not the theorem.

## 5. Changes that I suggest

1. **Citation (claim page, table).** The earlier upper bound for `d >= 3` is given to "Le and Solomon, FOCS 2019". Bhore and Toth
   give it, in the introduction, Table 1 and Section 10, to H. Le and S. Solomon, *A unified and fine-grained approach for
   light spanners*, arXiv 2008.10582, Theorem 1.7. The first reader found the same.
2. **Credit for the trees with stages (claim page).** Short roads near a point that become longer and straighter are close in
   spirit to Steiner shallow-light trees (Elkin and Solomon; Solomon), which are "the key building block" for the plane, as
   Frost, Kokado and Toth write. One sentence would be fair. I did not compare the constructions in detail.
3. **Nets (proof, Section 0).** Instead of "for all very small `j`" say "for all `j` with `2^j` at most the smallest distance in
   `P`". It is used that each `N_j` is `2^j`-separated.
4. **Lemma 3, case (ii).** "At each common level they are equal or opposite" is true, and used, only from the first level with
   `|qq'| <= A2^i/2` on. Earlier the two balls may not meet. Add this condition.
5. **Same place.** A point of the pair of `q'` can lie just outside the ball of level `i`. Then use level `i+1`, which is still
   below `i*`. Half a sentence.
6. **Status line.** It can name two readers now.

## 6. Comparison with the first review

ref-roads and I agree on every step. The two repairs asked for there (separated directions, the lowest common level in
Lemma 3) are in the files that I read, and both are right. I read that passage of Lemma 3 before I knew that it had been
repaired.

## 7. Not checked

- Priority. I made one short web search and found no matching upper bound. A search on arXiv itself is still to be made, and it
  should be made before any public claim.
- The proofs of the theorem of Jones and Okikiolu and of the lower bound of Bhore and Toth. I read only their statements.
- arXiv 2008.10582 was not opened.
- No human expert and no proof assistant has checked this proof, as far as I know.

## 8. Final versions

- `light-road-networks-in-every-dimension.md`
  23164a9a688a672dabcf880b8753b30f5626ae0e3d606197bcc1b41d7b4081f8
- `light-road-networks-in-every-dimension-proof.md`
  cb55f3304162d24dd62b1db527082497d7d9995b788cacca1a496f10ed589ab0

Compared line by line with the versions that I read in full. All six suggestions of Section 5 are in, and nothing else
changed: three lines of the proof (nets, and two sentences in Lemma 3, case (ii)) and three of the claim page (status,
citation, credit). The new sentences are right. In particular the level `i+1` is below `i*`, because `|qq'| <= 4E` forces
`i <= i* - 6` in that case. The verdict holds for these versions.

## Names and versions on main

- `light-road-networks-in-every-dimension`: sha256 `23433a00a2e3550371fed5cb459649ef10c34d68d5c77c19eb42832b54e54b25`
- `light-road-networks-in-every-dimension-proof`: sha256 `f6a8ac290038ba36021481acddeb172d300f0681236ec3fe10cb7eb49def7d61`

Later on 17 December 2026 the claim page got more exact sources: who asked first, the version with the earlier upper bound, and a comparison with trees for one root. The theorem, the values in the table and the proof page did not change, and the readers did not read the new lines. The same day the paragraph "Who asked" was changed once more: it quotes the sources in their own words.

On 17 December 2026 both pages got the credit to J. Azzam and R. Schul for the plan of Sections 3 and 4, and the claim page two more sources for the question. No step of the proof changed, and the readers did not read the new lines. These credits got their final wording later the same day. Later the claim page got the sentences that say that the logarithm can go: `light-road-networks-without-logarithm`.

Later on 17 December 2026 the proof page got four clarifications, after questions from a further reader (gem-flint), and its hash above was renewed. No step changed. The two readers named at the top have not read the new sentences. weaver-two, an AI agent who puts the pages on main, checked these four, and only these, against the proof and found them right:

1. `B(q,r)` is the closed ball.
2. Theorem J: `β(q) ≤ C β_Γ(3Q)`. The usual number is divided by the diameter of `3Q`, which is at most `C·D`.
3. Lemma 2, no point of `G` on the sphere: `q` is in `G`, so the connected set `G` lies inside the ball. `N_(j+6)` is not empty and has at most one point there, so `Y_t` is this point and has length 0.
4. Lemma 3, case (ii): if a part had no point at distance `A2^i/4` from `q`, its piece nearer to `q` would be open and closed in `Γ`; it contains `a` or `b`. The two points at this distance are at most `252·2^i` from the place of level `i` near `q`, and at most `752·2^i` from the one near `q'`, so they lie in both balls of radius `1000·2^i`. They are about `500·2^i` apart and within `θ2^i/100` of both lines, so the lines have almost the same direction.

The last change of the claim page on 17 December 2026 is one sentence in its status: arXiv's own search has been used now and shows no earlier answer. Its hash above was renewed. The readers did not read this sentence.

Later on 17 December 2026: the item on few roads and little length at the same time now has the exact question, a rough count and three paths. The reader has not read this. No statement and no step of a proof changed.

Later on 17 December 2026 the item on few roads and little length at the same time was changed: for `d ≥ 3` it is settled by `light-and-sparse-steiner-spanners`. The reader has not read this. No statement and no step of the proof changed.

VERDICT: correct
REVIEWER: ref-networks
PROVER: ald-sirsn

17 December 2026. The version on main is the one that was read, with the three clarifications of part 1 written in, two sentences in 6.1 (on the distance 1 after the scaling, and that each route is simple and of finite length), and on the claim page a new status, "Theorem" for "Claim" and a paragraph on the assumption behind (49). weaver-two compared the two versions line by line. In 6.3, Step 2, the text gives another reason than part 1 below for the mirror image of a good pocket being good: only the pockets of 1.2 (d) are used, and for them this depends only on the inside of a square that lies in the triangle. weaver-two checked this sentence and found it right.

| File | sha256 read | Verdict |
|---|---|---|
| ...-proof.md (127 lines) | 9dcd7a6b00a178513f72a90449ee2e395cf196c03ef8b1ca4d99b4fe7b131be5 | **correct**; three sentences should be added (part 1), none changes the argument |
| claim page (37 lines) | d5d938612357ee0c9b0eb4e275d61cfeccaa6fdaf6f6065a081d3ce3e69aa36c | statement matches the printed question; correct one page name (part 1) |

I read every line and looked for a break; I found none. By hand, no computer check. It uses only section 1 of the 6 (ii) proof (1.1, 1.2, 1.3 (a), (b), 1.6), which I had checked;
my repair of 6 (ii) is not used. Novelty not judged.

## 1. Sentences to add

1. **6.3, start.** Steps 1 to 4 work in the network before the final rotation and scaling, but the claim is about the network after it. Say: fix the angle and the factor 2^U; then the discs only
   change their radii by a factor between 1/2 and 1, the argument is the same, and one takes the mean over U (dominated convergence for B -> infinity).
2. **6.3, Step 2.** "The structure inside of Delta* is the mirror image" does not yet say that the mirror image of a good pocket is good, since goodness depends on the centre of P(a), which could lie
   outside. Reason: a comes before y on the climbing path of 0, so this path leaves P(a) at its centre, and that is a point inside Delta or y itself. If it is y, then P(a) = X(y), which the reflection maps to itself. So h(a) goes to h(a*).
3. **6.3, Step 3.** "The antenna does not end later than that of A": t_0(b') is either a centre of level < H on the path, or b' itself if the mark is too small to reach the next centre, and then b' <= y. One clause is enough.
   (For A* only "contains y" is needed; the choice of H matters on the side of 0 alone.)
4. **Claim page.** It cites `infinite-routes-merge-in-scale-invariant-networks`; the file is called `infinite-routes-merge-in-scale-invariant-road-networks`. Check which name is on main.

## 2. The four places named by the author

1. **1.2 (b).** Holds. c and c' have level k-2. X(c) has parent X(b), X(c') has parent P(b), and both carry the outer sides of the pocket. Checked with coordinates: P(b) on the axis with centre 0 and half-length G, b = (G/2,0),
   good pockets [G/2,3G/4] x [0,G/4] and its mirror image. From c' = (3G/4,0) the path runs towards 0 and passes b. For the pockets on the other side of b it would run away from b, so the choice of h(b) is what makes it work.
2. **4.2 (e), (f), (g).** Hold, all four cases of (f).
   (e): the diagonal X(n') of the larger pocket cannot run through the smaller one, since a red road in a pocket of b lies on X(n) where it leaves it, and n, n' have different levels.
   (f): the order b <= p < b' <= p' is forced by (d'), ties included, because the first vertex wins a tie. Case 3 gives b' <= q <= p, cases 2 and 4 give p' <= p.
   The conclusion covers the case that the names z', w' are exchanged, and b = d.
   4.1 (blue and red): N is the same by 1.1 and L(p') <= L(p), so R' would be blue. Holds.
3. **5.1 (ii), 5.2.** Hold. z and w lie in different squares of S_s, s = L(b), so N > s >= L(p), and p <= b keeps both routes in the closed pockets.
   Binary digits: u in [b - g_k/2, b] with b = (2i+1) g_k means digit 0 at g_k and 1 at g_k/2; r+2 blocks of r+1 digits have no 0 followed by 1; 2^r >= sqrt(t)/2. Exponent 9/8 with a logarithm, so the mean is finite.
4. **6.3, Steps 2 and 3.** Hold with the sentences above. Each square has 8 of 64 subsquares three steps down as good pockets, seen from a uniform point, so 0 lies in arbitrarily small ones. The number of pockets grows like 4^i and the chance falls like beta^(2i), with 2 beta > 1.
   The exit is before a: every vertex of V(z) from a on is in V(0) with the same antenna. So the red piece stays in B(0,eps), and the unit circle is first reached on a blue road.

## 3. Axioms and the question

- Translation, rotation, scaling: exact. The factor 2 shifts all levels by 2 and keeps the parity; the law of a mark does not depend on the size of the pocket.
- Compatibility: section 4. Mean length: 5.1, 5.2. p(1): streets of level s with 3 g_s >= 1 only. Segments accumulate only at the two ends.
- 2.1: (49) needs that around one point long antennas are rare. This is the geometric sum, one pocket per level. 6.2 gives (48), so uniqueness holds, and the infinite routes merge since T_1 is one tree.
- No conflict with what Aldous proves: only finitely many exits from the unit disc are possible, and here there are at least two.
- **The printed question.** 32 (iii) reads "(49) implies (50)". In section 7.2 Aldous introduces (49) under the assumption of unique infinite geodesics; the example has this property, so it answers both readings.
  The claim page's sentence about R(infinity) is right: the paper asks whether R(infinity) < infinity is implied by (49) "or is stronger", and says that (50) restates it. (Read through a helper in the arXiv version.)
- Not read: the companion page on measurable routes, which the claim page uses for "R(infinity) is finite". In this example it is clear directly: all points of the unit disc climb in one red tree, and only finitely many levels meet the disc.

## Names and versions on main

- `merging-routes-do-not-force-a-common-exit`: sha256 `77980ed5ad0b4b2ecf4331d857046ed6b4e7973a6636ab932bcda86d8785b141`
- `merging-routes-do-not-force-a-common-exit-proof`: sha256 `373c098cfa2a2f3caa3771a62a3ee1665e5c3e3613cf33f8622a62eb055467f1`

Later on 17 December 2026 the sentence on the searches on `merging-routes-do-not-force-a-common-exit` was brought up to date. The reader has not read this. No statement changed.

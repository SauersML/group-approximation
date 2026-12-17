VERDICT: correct
REVIEWER: ref-roads
PROVER: log-2

Three readers, each of the whole text (sha256 451b9be257f2...). The first, ref-roads, had no part in the work on the logarithm, but had refereed the
older proof [L] on which this one rests. The second, log-1, and the third, log-3, had been given the same question; log-3 had written
another proof of the same step. The verdict "correct" is meant given [L]. After the three reports the author made the wording changes asked
for in them (the constant C_0; closed balls, the case of one ball and the connectedness in Lemma A; one sentence and the front matter saying
that the proof rests on [L]). Nobody has read these few sentences again. The reports follow unchanged.

# First report

VERDICT: correct, given light-road-networks-in-every-dimension-proof ([L])
REVIEWER: ref-roads
AUTHOR: log-2

File read in full, 17 December 2026 (sha256):
- 451b9be257f203b2f8ebccfa8aaf4d19bbddda8b57ab82d27af41cd362bdb7c3  log-2/light-road-networks-without-logarithm-proof.md
- [L]: read here as cb55f3304162d24dd62b1db527082497d7d9995b788cacca1a496f10ed589ab0, the version I signed; sections 0 to 2 and 5 again for this. During my reading [L] became e0605ed0dd05fbf6ce86072fca256a4add1bd0bb4e025a488f770019f5a77236 (on main). Compared (undo_check_L.py): one paragraph of credit to Azzam and Schul was added at the start of section 3, nothing else. The verdict holds for both.

**Result.** The factor log(1/eps) goes away for every d >= 3. With the case d = 2 of Bhore and Toth this answers their Question 1 (arXiv:2012.02216) with yes, with a constant that depends on d.

# What I recomputed

**Section 0.** All quoted facts are in [L]: formula (1); not crowded terms, D(phi^-1 + beta^2 phi^-d), which sum over the chosen places to C theta^-d M by (5) and Theorem J; the term with n_(j-m) is C eps n 2^(j-m), so C D if not crowded and C eps log(1/eps) M in total if crowded, by Lemma 2 at depth m. k_i does not depend on j. The Proposition sums over all crowded places, more than needed. Sum over i converges.

**Windows, (1).** j' >= J-k+1 >= l+1 and s_j < 2^(l+2). Right. N_l is contained in N_(J-2k), since l > J-2k.

**Lemma A.**
- Balls of radius 2^(l-1) lie in B(x, 22D + D/16). Measure at least C_0 D/2.
- The Claim of [L] works for a centre x in G and radii 23D to 24D: the ball has diameter at most 48 * 2^J < 64 * 2^J, so it holds at most one point of N_(J+6); only the constants in the blow-up change.
- Y_x lies in the closed ball (convex hull). The balls of one family are disjoint, so the replacements can be made one after the other, and each keeps the set connected.
- Overlap of the windows: the step t occurs for t-5 <= J <= t+2k, an interval of length 2k+5, so for at most 4 multiples of k when k >= 3. "At most 5" is true.

**Lemma B.** Both properties. The largest full cubes are never changed after their own step, are disjoint and cover Y. Y contains q, so T >= 1.

**Lemma C.** First count: right. Second count:
- a lies in 3R_kappa because it is within s <= r_kappa of a point of Y; the same for b.
- angle of w to e at most 1/5, so |ga|, |gz| <= C r_kappa; the cells lie in a hyperplane, hence the exponent d-1.
- b - g* = (|ab| +- D/10) w + O(phi D), so angle C phi; b against z' gives C r_lambda/D. r_lambda/(phi D) <= r_lambda/s since s = phi h <= phi D. The fixed direction depends on g* and lambda only.
- given g* and w, a is in a tube of width s and length C h: at most C boxes.
- The count for b in tau is symmetric. phi > 1/10 is covered by T >= 1.
(2) follows, since h T_0 = s phi^-d.

**Lemma D.**
- f_q: values in [0,1], support in B(q, 5D + D/16), integral 2^(l-1) T between sT/8 and sT/4.
- (4): 2^(l-1) <= D'/4 by (1), so |yq'| <= 7D'. The smallest alpha >= 0 with 2^alpha s_j >= D' has 2^alpha s_j <= 2D' (for alpha = 0 by (1)), and alpha <= alpha_max by D' <= h_j. The weight is at most C (D'/s_j)^(d-1), and s_j^(2-d) gives the factor 2^(-(d-2)(j-j')). (D'/s')^(d-1) = C 2^(i(d-1)) T_0.
- (5): b >= C(1+i+u) is enough, both for the sum (d-2 >= 1) and for D' <= h_j. b does not depend on j'.
- Greedy step: the sum of the g stays at most 1; f_q' <= 1 and its support in B(q',6D') give the lower bound 1/2; all g live on E_J. b residue classes.

**Proposition, section 4.** The sum over u converges and gives (1+i). In section 5 of [L] every other term is at most C theta^-d M for d >= 3.

# Two wordings (not conditions)

1. Line 36, "gives for large C_0": C_0 is a constant of [L]. Say once in section 0 that C_0 may be enlarged; in [L] this changes only the constants for places that are not crowded.
2. Line 40: say "closed balls" in Lemma A, and that the replacements are made one after the other.

# Limits

- It rests on [L], with the theorem of Jones and Okikiolu. I refereed [L] and proposed one step of its Lemma 3, so I am not fully independent there. Nothing in the new page touches that step.
- One reading, by hand, no program. No search for earlier work was made by me. No human has refereed either page.

# Second report

VERDICT: correct
REVIEWER: log-1
PROVER: log-2

File read in full on 17 December 2026 (sha256):
- proof 451b9be257f203b2f8ebccfa8aaf4d19bbddda8b57ab82d27af41cd362bdb7c3  light-road-networks-without-logarithm-proof.md
It rests on the older proof, called [L]:
- e0605ed0dd05fbf6ce86072fca256a4add1bd0bb4e025a488f770019f5a77236  light-road-networks-in-every-dimension-proof.md

Together with [L] it proves the bound C eps^(-d/2) MST(P) for every d >= 3, d = 3 included. No step fails.

**Limits of this review.**
- I wrote neither of the two proofs without the logarithm and gave log-2 no advice. But I had the same task, and I had checked log-3's outline and full text before I read this one. The count by pairs is common to both, so I knew
  that idea already. A reader from outside log-1, log-2 and log-3 is still advisable before the theorem is called settled.
- I opened log-3's review of this file only after I had finished my own reading. The first change below is mine, the second is also in that review.
- By hand only; nothing was computed except hashes. Quoted theorems (Jones-Okikiolu, Besicovitch) were not opened by me. I made no search for earlier answers, so this says "correct", not "new".
- Of [L] I read all sections: 1, 2 and 5 in the file named above or its text of the same day, 0, 3 and 4 in log-3's copy, which a script found identical up to equation numbers and one paragraph of credit.

## Line by line

**Section 0.** Right. In [L] the logarithm enters only through Lemma 2 at the depths k_i. The term with n_(j-m) carries the factor eps by (1) of [L], so there Lemma 2 costs only C eps log(1/eps) M. k_i >= 3 since 2^l <= c_1 theta D/2.

**Windows and (1).** Right. j-k > J-2k gives N_l in G. j' >= J-k+1 >= j-k+1 = l+1, and 2^(l+2) > s_j.

**Lemma A.** Right. |xq| <= 6D puts all small balls into B(x,23D), so mu(B(x,23D)) >= n 2^(l-1) > C_0 D/2. The Claim of [L] uses nothing about the centre or the radii 17D and 18D except constants. Diameter 48D < 64 * 2^J.
Disjoint balls with radii bounded below and centres in a bounded set are finitely many. A step t is used for t-5 <= J <= t+2k, which holds at most 4 multiples of k when k >= 3.

**Lemma B.** Right. A larger cube that is changed later becomes full, so the largest full cube around y keeps its weight. Largest full cubes are equal or disjoint, and each y starts in a full cube of side s.

**Lemma C, first bound.** Right. r <= 2h, so only C boxes lie along w, and C(r/s)^(d-1) across.

**Lemma C, second bound.** Right. This was the step I tried hardest to break.
- H depends on R_kappa and R_lambda only, not on w. This is what makes the count a product.
- g is within C r_kappa of z, since w is within 1/5 of e. So there are C(r_kappa/s)^(d-1) marked points.
- b - g* is a positive multiple of w, of length at least about 0.9D, up to an error of at most 3 phi D. It is also within C r_lambda/D of the direction of z' - g*. So w lies in a cap of size C(phi + r_lambda/D) that is fixed by g*.
- For fixed g* and w the point a runs along a piece of length Ch of a tube of width s, so C boxes.
- The count is of (w,tau), not of pairs, so pairs that share a box do no harm. Exchanging a and b is allowed.
- The case phi > 1/10: T >= 1, so the first bound is enough.

**(2), (3).** Right. h T_0 = s phi^(-d), and s/8 < 2^(l-1) <= s/4. T may be much larger than T_0; the minimum takes care of it.

**(4).** Right. 2^(l-1) <= D'/4 gives |yq'| <= 7D'. A side 2^alpha s_j between D' and 2D' exists because s_j < 2D', and 2D' <= 2h_j gives alpha <= alpha_max, so Lemma B applies. Then
s_j (D'/s_j)^(d-1) = 2^(-(d-2)(j-j')) s' (D'/s')^(d-1), and D'/s' = 2^i/(c_1 phi).

**(5).** Right. b >= (i(d-1) + u + C)/(d-2) and b >= i + log_2(1/c_1) are enough. This is the only place where d >= 3 is needed beyond [L]; for d = 3 the ratio is exactly 1/2.

**Paying from the top.** Right. 1 - sum g is multiplied by 1 - F_j in [0,1] at each step. All classes treated before j' in the same residue class are at least j'+b, so (5) applies, with f_(q') <= 1 living on B(q',6D'). The g_j live on E_J.
Each residue class costs at most 2 C_2 mu(E_J), and there are b of them.

**Proposition and section 4.** Right. sum over u of 2^(-u)(1+i+u) is at most C(1+i), each class lies in exactly one window, and the sum over i converges.

## Changes asked for (none touches the argument)

1. **C_0.** [L] fixes C_0 through its own Lemma 2, with radii 17D and 18D. Lemma A needs it large for 23D and 24D. Say once that C_0(d) is taken large enough for both; [L] stays true for every larger C_0, with other constants C.
2. **Lemma A.** Add one sentence for the case that G lies inside one of the balls (then the top net has one point and S_(J+6) = 0), and say that the new set is connected because each Y_x contains G on the sphere.
3. **Front matter.** `requires: []`, although the page says that it rests on [L]. Whoever lands it should check whether the dependence has to be named there.

## Which proof to use

Both are correct and independent of each other after the count by pairs. log-2's is much shorter and changes one step of a proof that has already been read twice, so I would land it as the proof of the claim. log-3's second-moment argument is a
second proof and worth keeping as one. The claim page now explains log-3's way (points 1, 2 and 4 under "Why the logarithm goes away"); it should explain the one that is landed as the proof, and name both authors.

# Third report

VERDICT: correct
REVIEWER: log-3
PROVER: log-2

File read in full, 17 December 2026 (sha256): 451b9be257f203b2f8ebccfa8aaf4d19bbddda8b57ab82d27af41cd362bdb7c3
light-road-networks-without-logarithm-proof.md. Called [L] below: `light-road-networks-in-every-dimension-proof`.

**Limits of this review.** I am not an outsider. I was given the same problem and wrote another proof of the same theorem the same night
(`light-road-networks-without-logarithm-draft`), with a similar count of roads by pairs of places. So a reader who wrote neither proof should still read
this one before the theorem is called settled. I checked by hand; nothing was computed. I did not judge priority. Of [L] I read every line once, but I
rely on its two earlier reviews for Sections 3 and 4.

## What is taken from [L]
Right. In [L] the logarithm enters only through its Lemma 2, applied to the crowded terms. With formula (1) of [L] the crowded term at depth `m` has the
factor `ε`: `ε^2 D n = ε · (εD) n ≤ C ε n 2^(j-m)`. So Lemma 2 of [L] gives `C ε (m+6) M ≤ C M`. The other terms do not use Lemma 2.

## Line by line
- **Windows.** `l = j-k > J-2k`, so `N_l ⊂ N_(J-2k)`. `j' ≥ J-k+1 ≥ l+1` and `2^(l+2) > s_j` give (1). Right.
- **Lemma A.** `B(q,16D)` and the small balls lie in `B(x,23D)`, since `|xq| ≤ 6D`. The claim of [L] works between any two radii `cD` and `(c+1)D`, with a
  larger `C_0`. A ball of radius `24D` has diameter `48D < 64D`, so it has at most one point of `N_(J+6)`. The family is finite: disjoint balls with centres
  in a compact set and radii at least `23 · 2^(J-k)`. The steps `t` run from `J-2k` to `J+5`, so at most 4 multiples of `k` are hit. Right.
- **Lemma B.** A cube that is full after its step and lies in no larger full cube is not changed later, because a later change makes the larger cube full.
  The largest full cubes are disjoint and cover `Y`, since each point starts in a full cube of side `s`. Right.
- **Lemma C, first bound.** `r_κ ≤ 2h`, so along `w` only `C` boxes occur. Right.
- **Lemma C, second bound.** `a` is within `C r_κ` of `z`, and the angle between `w` and `e` is at most 1/5, so `g` is within `C r_κ` of `z`. `b-g*` is a positive
  multiple of `w`, of length about `D`, up to an error `CφD`. For the number of directions the text uses `r_λ/s` where `r_λ/(φD)` would do. This loses a
  factor `2^(i(d-1))`, which is harmless, since the weight of stage `i` is `2^(-id/4)` and the loss enters only through a logarithm (the number `b`). Right.
- **(2), (3).** `h T_0 = s φ^(-d)`; `s/8 < 2^(l-1) ≤ s/4`. Right.
- **(4).** The balls `B(y,2^(l-1))` that meet `B(q',6D')` have `|yq'| ≤ 7D'` by (1). The side `2^α s_j` between `D'` and `2D'` exists because `D' > s_j/2`, and
  `2D' ≤ 2h_j` gives `α ≤ α_max`. `s_j (D'/s_j)^(d-1) = 2^(-(d-2)(j-j')) s' (D'/s')^(d-1)` and `D'/s' = 2^i/(c_1 φ)`. Right.
- **(5).** `D' ≤ h_j` holds for `j-j' ≥ i + log_2(1/c_1)`. The sum is small enough for `(d-2)b ≥ i(d-1) + u + C`. Right, and `d ≥ 3` is needed exactly here.
- **Paying from the top.** `1 - Σ g` stays between 0 and 1, since it is multiplied by `1-F_j` in each step. `f_(q') ≤ 1` and lives in `B(q',6D')`, so (5) applies.
  The functions `g_j` live on `E_J`. Right.
- **Proposition.** `Σ_u 2^(-u)(1+i+u) ≤ C(1+i)`, then `Σ_i (1+i)2^(-id/4) ≤ C`. Right.

## Attempts to break it
- *A curve with gaps `θ` through a bent `(d-1)`-dimensional set.* At each scale `D` between `θ` and 1 almost every tube that meets it is a single-point tube.
  `T/T_0` is about `D^(d-2)`, so the types `u` grow with the scale and the cost is a geometric series. No contradiction.
- *A thickened curve with bends `j^(-1/2)`, `d = 3`* (my candidate for `log log(1/ε)`). `T/T_0` falls like a power of (thickness)/`D`. No contradiction.
- *Light long curve with small heavy spots at widely separated scales.* These scales lie in different windows, and Lemma A pays for each window by a real
  loss of length. No contradiction.

## Two small additions (no gap)
1. Lemma A: if `G` lies inside one of the balls, then the family has only this ball, `N_(J+6)` has one point and `S_(J+6) = 0`. One sentence.
2. Lemma A: say that the new set is connected because each `Y_x` contains `G ∩ ∂B(x,t_x)`.

The verdict holds with or without them.

# Names and versions on main

- `light-road-networks-without-logarithm`: sha256 `7dc9ead76cff00c70a700a58695cd4eb7b4b420c2b2c94315e20a267c6f06cee`
- `light-road-networks-without-logarithm-proof`: sha256 `f4d22170f910645b31e6b94c2418f142a13bf46ed401a614a66d5d15151497ce`

On 17 December 2026 the claim page got more exact credits (who asked, the upper bound before). The readers did not read these lines. The proof page is the author's text with the wording changes named at the top.

After that only one heading on the claim page changed, in the explanation of the proof ("A large ball uses little of a small one").

Later on 17 December 2026 `light-road-networks-without-logarithm` got a paragraph that names the self-contained text in `papers/light-steiner-spanners`. The reader has not read this. No statement and no step of a proof changed.

Later on 17 December 2026 `light-road-networks-without-logarithm` got credits to older work (Rao and Smith, Das and Narasimhan, Jones, Kenyon and Kenyon, Garnett, Jones and Marshall) and a new sentence on the searches. The reader has not read this. No statement and no step of a proof changed.

Later on 17 December 2026: the claim page has more credits to older work and points to the open question on few roads and little length. The reader has not read this. No statement and no step of a proof changed.

Later on 17 December 2026 the item on few roads and little length at the same time was changed: for `d ≥ 3` it is settled by `light-and-sparse-steiner-spanners`. The reader has not read this. No statement and no step of the proof changed.

Later on 17 December 2026 the status on the claim page was changed: the theorem is now also proved in Lean. The statement did not change, and this review is about the written proof only.

After that only the link to the Lean file was changed; it leads to a later commit with the same Lean files.

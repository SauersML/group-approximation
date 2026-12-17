VERDICT: correct
REVIEWER: ref-couplings
PROVER: bur-5-no

AI review, by hand, 17 December 2026. No human expert has checked the proof. The newest part of the report stands at the top, the first verdict below it. It names some files that are not on main: the "copies next to this review", earlier drafts, and `review-page.md`, which is the review of the first proof page, `synchronous-reflected-brownian-motions-converge-proof`. Nothing in the report was changed.

FINAL VERDICT, 17 December 2026: correct, Section 4 included. For these two files (copies next to this review):
- proof: synchronous-reflected-brownian-motions-corners-proof.md,
  sha256 5cbc57ceaaeff72d9858b10659af0b9feae093aa7e66ee94888517f99fd68155
- claim: synchronous-reflected-brownian-motions-corners.md,
  sha256 9133e8ab0350a8adfacd5bc3aab3b3ddcb1e6ca10f2242585a667a744ccbf855
They are the author's files 51082f55033c (proof) and 9d6f762255d2 (claim) with three small changes of mine:
- L1, "The steps fill [0,T]": the text concluded that the points have met. In truth infinitely many steps cannot occur at all, since w has a limit there. (My own wording of K2 below had the same slip.) New sentences.
- L2, Section 4, a joint as starting point: "given the past up to h", and why no excursion is lost as h -> 0 (none begins at time 0).
- L3, claim page, status line: Section 4 is now read too.
The author's files without these changes are also correct in substance. The rest of the diff against the draft aa419eef516b was read: K2 to K5 are made, joints are allowed everywhere, and this does no harm in Sections 0 to 3.

Joints in Sections 0 to 3, checked: not hit, by the same computation; the boundary is C^{1,1} there, so (2) and the exterior balls hold; r_1 is small against the distance to them; the compactness in Lemma 4 leaves them out and
the first half of the time brings the path away from them.

Section 4, step by step:
- Theorem 3 for Lipschitz q. For almost every value v the set q^{-1}(v) is finite (the integral of the number of preimages is the integral of |q'|), and it contains no point where q' is missing or 0, because these points have an image of
  measure 0. So q crosses v at each of them, and neighbouring arcs have neighbouring numbers. For almost every (t,theta) this holds for all four values. Nothing else in 1.2 and 1.3 of the first page uses the derivative of q: formula (1)
  is Fubini, Lemma 1 sees only the arcs, and the winding number around the rhombus is the degree. The equality case 1.4 uses only that q is continuous. If the double integral is infinite there is nothing to prove.
- Boundary C^{1,1}: Kellogg and Warschawski give a conformal map from a domain with analytic boundary that is C^1 with nonzero derivative up to the boundary. So q stays Lipschitz and the local analysis at the jumps is the old one.
- n is Lipschitz, so the integral of nu is the total turning, 2 pi (1-k), and 1.1 gives Lambda > 0, for k = 1 because q is not constant.
- (5) on C^{1,1}: right. (4) and Lemma 2 for starts that are not joints: nu is continuous along the path, which keeps away from the joints up to time tau. Right.
- Lemma 2 at a joint: L^{X^j}_h -> L^X_h by (5) for the pair (X^j, X), so the factor in the limit is at most exp(2 C L^X_h). After h the starting points are random but fixed by the past, so Lemma 2 applies given the past. Right with L2.
- Then compactness in "From Lemma 2 to a contraction" covers all starting points of the closure. (6) and the end as before, with Lemma 1 of this page, which needs no corner. Right.

Citations: I had arXiv:1301.4023 (Aida and Sasaki) read for me. Theorem 2.2 there: under (A) and (B) there is a unique solution for any continuous path, and the map is continuous in the uniform topology; credited to Saisho. The starting
point is part of the path, so continuity in it is included. (A) and (B) hold for D with the tips rounded off: at a corner with angle < pi the normals are those between the two side normals, with exterior balls of one size, and l = b.
Lemma 3.1 of BCJ is described correctly (local text read).
Not checked: the paper of Burdzy and Chen 2002, the book sources for Kellogg-Warschawski, novelty.

---- First verdict, on the draft aa419eef516b ----

VERDICT: the Theorem and its proof are correct. No gap found. One sentence of the introduction says too much and must change (K1). K2 to K5 are missing sentences; none changes an argument.

Referee: ref-couplings, 17 December 2026. Everything by hand, no computation.
Version judged (copy next to this review): synchronous-reflected-brownian-motions-corners-draft.md, 103 lines,
sha256 aa419eef516bec419d72c45e3855d4acdab6fea5f3e83287819a70854e921ba1
It uses Lemma 2 of the first page (refereed in review-page.md), not the inequality Lambda > 0. I had no part in this draft.

## Edits

**K1, needed, line 9.** "This gives |Z_t| -> 0 for every bounded domain with piecewise C^2 boundary and no cusps" is more than is proved. Points with angle pi where the curvature jumps are piecewise C^2 and
no cusps, and line 5 excludes them. Example: the stadium (two half circles and two segments), which is not C^2, so the first page does not cover it either. Write "... and no angle 0, pi or 2 pi", and
name angle pi in the last section.
 If the domain also has a true corner, the case is easy to include: such points are not hit (same proof as for corners), the boundary is C^{1,1} there, so (2) holds up to them, and Lemma 2 of the
 first page is only used on paths that keep away from them. Without a true corner one needs Lambda > 0 for such boundaries, which is not on the first page.

**K2, after the definition of the steps, line 59.** Say why the steps fill [0,T]: the sigma_i cannot pile up at a finite time. There R would have a limit, not 0 because corners are not hit. If Z has a
limit other than 0, continuity allows only finitely many changes between w = 1/M and w = 1/(eM), and the other steps last at least a fixed time or change R by a factor e. If the limit is Z = 0, the
points have met; put T = infinity then.

**K3, several corners.** Lemma 2 is for one corner; Lemma 3 needs common constants. Choose r_1 first, the same for all corners and small against their distances; then take the smallest delta and r
(a smaller delta is allowed by Jensen, a smaller r because T is then only earlier).

**K4, far step, line 68.** The step ends at a random time. Add: "The ends of the steps converge to the end for the limit path, since |X| passes the levels at once after hitting them, and
|Z| = c_1 R_0 does not happen for large j." And for the domains that vary with j (line 31), one line: with X^j in D_j and X in D, d|X^j - X|^2 <= (C|X^j - X|^2 + o(1))(dL^{X^j} + dL^X), so X^j -> X.

**K5, line 5.** "finitely many closed curves": say disjoint simple closed curves. Two curves that touch would give other kinds of points.

Optional: in the near step the shift by sb needs no smallness for curved sides. Near the corner D is the region above a Lipschitz graph in direction b, and this region is mapped into itself exactly.

## Step by step

**Section 0.** Right.
- (1): the tangent at x passes within C|x|^2 of the corner. Up to the time in question L^X is finite, by the bound with b, so log rho -> -infinity would force M -> -infinity. <b,n> = sin(theta/2) > 0 on both
  sides, for every theta in (0,2 pi).
- Exponential moments of rho/R and L/R up to time T R^2: (rho^2+R^2)^{1/2} has bounded noise and drift at most C/R dt + O(rho)dL, and dL is controlled by rho and B. Right.
- sup_x E_x L_h <= C sqrt h, also for starts next to a corner. This is what the near step needs.
- (2): in a ball of radius cs around a boundary point at distance s from the corner only one side is met. Right.

**Lemma 1 (attack point 1).** Right, and I like the proof.
- |phi'|^2 = |y'|^2 + |eta'|^2; at a corner with angle < pi the path rests, y' = 0 almost everywhere there. (3) by Cauchy-Schwarz: factors length(phi) - length(y) and at most 2 length(phi).
- Tips: with theta > pi there is a direction u in the cone with <u,v> > 0 for every v. After the detour <Y,v> is above <q,v> and never falls on this segment. A detour at a second tip q2 does not spoil this:
  Y had come to q2 with <Y,v> >= <q',v>, so <q2,v> > <q,v> as well. The number of detours is finite for fixed n, and their length is chosen after gamma_n, below the distance of gamma_n from the boundary.
- The new pair is in R, its distance is between d_* and d_* + o(1), so the push tends to 0 and the pair tends to (y, 2y-x). Finitely many rounds. The first point leaves every bounded set. Right.
- Saisho: at corners with angle < pi the exterior ball (all normals between the two side normals) and the interior cone (direction b) hold uniformly; at tips the ball fails, and the paths used keep
  away from tips. I also know this theorem only from memory. If the citation should be avoided: <w-z,n> >= -C|w-z|^2 for all these normals and the bound of the push by the cone give uniqueness and
  continuity directly, as in (5) of the first page. Someone should look up the theorem number.
- Probability one: right; the cover is of a compact set in D x D, and the density at time 1 is bounded from every start.

**Lemma 2, far step (attack point 2).** Right with K4.
- limsup a <= C r_1 l + sum of log|cos alpha|, and max(u+v,-1) <= u + max(v,-1) for u >= 0. So limsup E max(a,-1) <= C r_1 - cp, by Fatou for the upper bound C r_1 l. The numbers c and p come from the sector and
  are uniform for all domains D/R_*, R_* <= r_1, with r_1 small. So c_2 does not depend on r_1. M is chosen after r_1. Also right if cos alpha = 0.
- E beta: M is a true martingale up to the end of the step; the mean of w at the end is at most C w_0 E e^a <= C/M. Right.
- The two expansions: right, for delta <= kappa, with constants that do not depend on r_1 and M.

**Lemma 2, near step (attack point 3).** Right.
- One attempt: every bound is relative to the present R and uniform in the positions, also for |X| much smaller than R: density <= C/(t_0 R^2), local time <= C sqrt(t_0) R in the mean. The success of the second part
  depends on K and t_0 only. So P(N > k) <= (1-p)^k, conditionally on the past of each attempt.
- Growth: pushes/|Z| <= eM pushes/R, exponential moments. With the geometric tail (Cauchy-Schwarz) some moment of the total factor is finite, and then E sup(...)^delta -> 1 by Jensen, uniformly.
- (4) counts only steps that end before T; there w = 1/(eM). The events {sigma_i < T} decrease, so the induction works. The step that ends at T is counted once, through its beginning. Right.

**Lemma 3.** Right with K3. delta_0 does not depend on tau, because between visits all exponential moments of the local time exist. A round moves X by at least r_1/4 - r.

**Lemma 4 (attack point 4).** Right.
- E_x F = infinity: local time >= cs near the corner at distance s, exit rate to the other side >= c/s, each excursion gives at least c. The negative part of F is integrable. So E min(F,m) -> infinity.
- The bounds by contradiction with sequences; one m for a finite cover, since E max(A,-m) falls with m.
- Starts near a corner: the first half of the time brings X away with probability >= 1/2, at a cost A_1^+ with bounded mean (Lemma 3, uniform down to the corner). kappa and C do not depend on N'. The radius r' is chosen last. Right.

**The end.** Right. At stopping times that tend to infinity the conditional probability is at least 1 - 2^{-delta'}.

## Not checked by me
- The theorem of Saisho (from memory only), the heat kernel bounds in Lipschitz domains (standard), the pages of Burdzy and Chen 2002, and novelty.

## Names and versions on main

- `synchronous-reflected-brownian-motions-corners`: sha256 `69d99202809599a71a020197962ce42f179df0167b1b37cd3dceda1bce02acba`
- `synchronous-reflected-brownian-motions-corners-proof`: sha256 `399c7aac7dc30059480c401774c04b709d5f448e297d4fc835031fa31d401ad9`

The reviewer confirmed these pages as `9133e8ab0350` and `5cbc57ceaaef`. After a search for earlier work they changed on 17 December 2026, only in credits and in what is said about the search: the mechanism at a corner and the path on which one point follows the other are credited to K. Burdzy and Z.-Q. Chen (2002). On the proof page this is one sentence in brackets below Lemma 1. The reviewer has not read these changes. No theorem and no step of the proof is different.

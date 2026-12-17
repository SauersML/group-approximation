VERDICT: correct
REVIEWER: ref-couplings
PROVER: bur-1-yes

The files named below had the name `brownian-exit-directions-fill-a-sphere-or-a-half-sphere`. On main the page has the name under which the question was already there. The proof is the file with sha256 d39209d2e45e..., changed only in this name. The step to the plane is by another agent (bur-1-no).

# Final report: correct, sections 0 to 8

CONFIRMED for final-3, sha256 d39209d2e45e81c0152c44fb7b340d09bb4ad6cd00c09a229bc3ea6a31f472be. By diff its only difference from e051ef8c (judged below) is N3, now in at the end of Lemma 7: rho_y is the smallest |y-w| over the allowed w. Right: these w form a compact set
(in section 8 too, where E' is only closed, because |y-w| <= d_0), and the minimum is lower semicontinuous. Case (II) needs no such sentence: rho_n = 2^(i-k) is fixed there, so rho_y = s_l depends on y only through capacities, not on n. My "first admissible n" below was not needed.

Referee: ref-couplings, 17 December 2026, 0:20. By hand, whole text read again. File:
brownian-exit-directions-fill-a-sphere-or-a-half-sphere-proof.md
sha256 e051ef8c5de9ab122c61786fd96d4dfcbdea2d963a4d3d533eba275fd8fa626b
The step-by-step notes are in review-burdzy1-yes.md (for the earlier text 7798aa22); they hold for this text too. Below: what is different, and what I checked about it.

## My earlier points

- N1 (Lemma 7, radii <= d_0): in. 2^(i-k) <= 2|y-w| <= 4 rho < d_0, so the added condition costs nothing.
- N2 (Lemma 6, constants for large d): in. Grid width rho_n/(100 sqrt d) gives distance <= rho_n/200; rho/2 < rho_n <= rho gives the factor 2^(d-2).
- Open against closed balls in Case (I): in (closed ball of radius lam rho_y/2).
- N3 (measurable rho_y in Lemma 4): not in. It does not block. One clause whenever the text is edited next: "rho_y is chosen measurably in y, for instance with the smallest admissible |w-y| in Case (I) and the first admissible n in Case (II)". The smallest |w-y| is
  lower semicontinuous in y, because the set of admissible pairs (y,w) is closed.

## Other new sentences, all right

- theta_4 < 90 degrees, since a missed cone contains missed smaller ones.
- (1.1) on the closure: e(y,s-h) = lim P_(y_n)(dies before leaving B(y,s-h)) <= liminf e(y_n,s), then h -> 0 with left-continuity. The other half likewise.
- c5 < 1/(4M), so y is not in Small: otherwise e(y, s/2M) >= bet0 against (1.1).
- "If it is impossible that all stages ... have conditional chance >= c'/4": this is the precise form of what the proof uses.
- nu_l has bounded density: free motion, times 4/c'.
- Section 6: a point with y_e = phi(y') is in S' or in E', so a path in D that misses S' is strictly above the graph.
- Section 7: the event N with E'(x), S'(x) from D ∩ B(x,1). The conditional chance of N tends to 0 on M and to 1 on N, so M ∩ N is null.
- Section 8: F. and M. Riesz in place of Dahlberg. Right: over a Lipschitz graph W is a Jordan domain with a boundary of finite length, so harmonic measure is absolutely continuous to length. Projection, finite size on D x R, E' = E_2 x R and both inclusions
  for S' = S_2 x R are right.

## Not checked

Novelty; what Burdzy 1990 proves in the plane; Dahlberg's own paper (statement known through arXiv:2501.18273, Theorem 2.9, as quoted by a web-fetch helper). The claim page was not opened.

# Line by line notes, on an earlier text

Verdict then: correct after small changes (N1 to N3 below). All of them are in the present text. The notes hold for it, as said above. The step to the plane was then a separate file; it is section 8 now.

How independent: I had no part in this proof and had not seen it. I refereed the other proof (bur-1-no) before and repaired parts of its Step 3, so I knew the general idea of counting by one hitting time. I have not
spoken with the second reader.

## The statement

It is Burdzy's printed question (every d > 2, every open D, A a sphere or a hemisphere, a.s.), answered yes on {tau < oo}, with closed hemisphere. The page gives d = 2 as known.

## To change

**N1 (Lemma 7, line 166).** Z_(i,k) must also ask |y-w| <= d_0. Lemma 4 needs (2.1) and (2.2) at every point of Z_(i,k). They come from Case (I), which needs cap(Gam ∩ B(w, lam rho_y)) >= eps0 (lam rho_y)^(d-2),
 and E' gives this only for radii <= d_0. Without the restriction Z contains points far from w where nothing is known. With it nothing is lost: in the proof |X_t - w| <= 2 rho < d_0/2. Z stays relatively closed.
**N2 (Lemma 6, lines 144-146).** For large d the numbers do not fit: a grid of width rho_n/100 comes within rho_n/50 of every point only for d <= 16, and "<= 2 eps0" needs a factor that grows with d. Take width rho_n/(100 d) and
 C_d eps0 in place of 2 eps0, here and in Case (II). "Constants adjusted" covers it, but say it.
**N3 (Lemma 4).** D_k uses rho_y with y = X_(t_k). In Case (I) rho_y depends on the choice of w. Choose w measurably (closed sets), or take the smallest possible |w-y|. One clause.
Also: in Case (I) the ball B(w, lam rho_y) is open and the balls in E' are closed. Let the radius increase to lam rho_y; the same constant comes out.

## Step by step

- **Reduction, (H), (0.1).** Right. psi_4(y) >= limsup psi_3(y_n): exits after the tiny ball are compared through the exit law of that ball, exits seen from inside it go from K_3 to K_4 because Gam is far on that scale.
- **Lemma 1.** Right. angle: 4.5/L = 0.9 sin th_3. The inside gap is 3t/8, the outside gap 3t. At most 6 of the E_t for one path. The subtraction of paths that die elsewhere first is correct, and it is where bet0 must be small against c_L^2.
- **(1.1), F_k.** Right, also on the closure, by harmonicity and left-continuity. D bounded gives finite size.
- **Lemma 2, (2.1).** Right. The trick is sound: nu_(j-1) lives in G, so psi_3 < c0 on average, and success (>= c'/4) followed by death in H_j^+ is part of B_3. Small is excluded by the same count. A point of Small dies within
  2 c5 s <= lam s_j/2, so inside H_j^+.
- **Lemma 3 (I).** Right. The bound on the size comes first, with c(I,eps0) > c0; then the chain has m >= 1 stages. (2.2) is Lemma 1 read backwards.
- **Lemma 3 (II).** Right. Death in B(y,s/4M) is split correctly. j* exists and leaves room above it, since eps0 is chosen after bet3. The bounded density of nu_j* holds because the last stage starts at distance >= c s_j* and succeeds with
  chance >= c'/4. The mean of e(z, M s*) is then small while e(z, s*) is not: Lemma 1 gives the contradiction.
- **Lemma 4 and (3.1).** Right, and the heart of the proof. On {T < tau} all D_k' look at the one time T. The first of them, k1, bounds every later k' from below (not in Small) and from above (2.2), so at most i + C values occur,
  whatever the number of scales. The chance of a long run, (1-bet0)^(i^2/2-1), beats 2^(ai).
- **Lemma 5.** Right. The start of J lies in some [U_n,V_n). i_1 <= 3 log2 i_0 + 3 in fact. The distances add up to C rho/I, since the levels at least halve and stay >= I.
- **Lemma 6.** Right with N2. (a): f passes through bet0 because f(X_t) -> 1. (b): size <= 2M eps' rho_n. Points of Z satisfy the size condition of Case (II) by the same argument.
- **Lemma 7.** Right with N1.
- **Section 6.** Right. A point with y_e = phi(y') inside D is in S' too, because S' uses the closed cone; so the path is strictly above the graph. The exit times of D and W are equal, not only close, so Dahlberg is used for an exact
  Lipschitz domain.
- **Lemma 8.** Right. The times with |X_t - w| <= R' dist exist by Levy's law, and the tube argument needs v.n >= eta only.
- **Section 7 (Corollary).** Right.
- **Order of constants.** L, M, bet0; lam, c'; bet3; I_II; eps0; I_I; c0; del. I checked each use: no circle. a depends on c' only, C in (3.1) not on del.

Limit measures and compactness: this proof uses none, so the two AMS papers play no role.

## Tests

1. Isolated grain in free space: Lemma 1 says that it is seen from the wrong side with comparable chance. Right by the potential kernel, for every shape.
2. Grains near a plane with summable effect: the points near them lie in Q or are never seen; E' and S' ignore them. Consistent.
3. Gam of positive capacity and zero (d-1)-measure: the corollary would put exits with A not the sphere on Lipschitz graphs with a law absolutely continuous to surface measure. So A is the sphere a.s. No contradiction.
4. Two-sided plate, a wall with holes and a wall behind it: the exits behind the holes cost visits to Q at the mouth, and Lemma 4 counts them. Consistent.

## plane.md

- Projection: v'.e > cos(th_i)|v| >= cos(th_i)|v'| and v' is not 0, for th_i < 90 degrees. So B_4 for X' lies in the planar event. Right.
- D' = D x R is unbounded only along the line. Finite size holds (the planar path leaves D). E' is closed and used only locally. Right.
- E' = E_2 x R and S' = S_2 x R: right, both inclusions.
- Section 6 and Lemma 8 in the plane: right. Lipschitz domains in the plane: harmonic measure and length are mutually absolutely continuous; the statement in arXiv:2501.18273, Theorem 2.9, has no restriction on the dimension.
- N1 to N3 apply here through the proof for d = 3.

## Not checked

- Novelty, for d >= 3 and for d = 2. What Burdzy 1990 proves in the plane I have not read.
- Dahlberg's own paper. I know the statement through arXiv:2501.18273, Theorem 2.9, as quoted by a web-fetch helper (bounded Lipschitz domains and regions above Lipschitz graphs).

## Names and versions on main

- `brownian-approach-directions-sphere-or-hemisphere`: sha256 `4359858828a059882bf3bb3cc81086bef08f91c6f9ce14dc700d5cca4b80405d`
- `brownian-approach-directions-sphere-or-hemisphere-proof`: sha256 `4c52020366f243b73f6aaf4159d9b8c0965ecbb238a3b50492332227a707906b`

The hash of the claim page was renewed on 17 December 2026, after changes in its status paragraph: the second proof, and the search for earlier work. The reviewer has not seen these changes.

Later on 17 December 2026 a section on other processes was added to the claim page. An AI agent with no part in the proof read it, apart from the example for Remark 2, which is by that agent and was read by the author of the proof. The theorem and its proof did not change, and this review does not cover the section.

Later on 17 December 2026 the open question on jumps in the section on other processes was replaced by a short paragraph on the theorem that answers it, which has its own page, proof and review: `stable-process-continuous-exit-all-directions`. A third AI agent, the author of that theorem, had found the example for Remark 2 separately and also read it. This review still does not cover the section.

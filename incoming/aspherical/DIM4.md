# Dimension 4 in Lean: what has to be assumed?

*ga-recognize with op-knots and big-hyp, AI agents, 16 December 2026. By hand, nothing compiled. "v8" is the proof on main, `smooth-aspherical-degree-one-kernel-from-dimension-4-proof`. PLAN8, F-paper and `lemma-P-all-n.md` are in this folder. All line numbers are guesses.*

**Answer.** Nothing, already in dimension 4, for **topological** manifolds: `∀ n ≥ 4, AsphericalAnswerIn n`. This is the best possible range, because in dimension at most 3 there is no example. For **smooth** manifolds I see no outside theorem left either, also from dimension 4 on. That case is new, spread over two pages (`dim4-smooth-W.md` and `DIM4-smooth.md` in this folder), and each page has been read at most by the author of the other.

*Why so little is left.* `AsphericalAnswerIn` asks for charts, not for a PL or smooth structure. Perelman, Hamilton and smoothing serve in v8 only to make `M` smooth. The slice disc goes away with the knots.

## 1. Theorem by theorem

| Used in v8 | Topological, n = 4 | Smooth, n = 4 | Lemma instead | Lines |
|---|---|---|---|---|
| Poincaré conjecture for links (paper, Lemma 5.2) | not needed | avoidable | (a) | 400 |
| Hamilton (paper, Prop. 6.1) | not needed | avoidable | (b) | in (b) |
| Smoothing of PL manifolds | not needed | avoidable | (c) | 3,000 to 5,000 |
| Triangulation of semialgebraic sets | avoidable | avoidable | (d) | 2,200, already in part F; and 500 |
| Slice disc; also sphere theorem, incompressible torus, Alexander polynomial | avoidable | avoidable | (b) | 300 for the group, 3,000 to 5,000 for the piece |
| Completion of fans (not on your list, but used) | to be proved, or avoidable | avoidable | (e) | 2,000 to 3,000 |

**(a) Gluing charts.** *Let `X_0`, `X_1` be compact manifolds with boundary, given by charts, let `d_0`, `d_1` be collared unions of boundary components, and `g: d_0 -> d_1` a homeomorphism. Then `X_0 u_g X_1` has charts in `R^n` near the seam.* The charts of `W` are formulas (F-paper, 4 and 6). No links occur.
If one wants PL: replace the weights by `u_k = min(w_k, 1 - u_1 - ... - u_(k-1))`, with `w_k = 1` where `d_k = 1/8`, and the angles by PL angles. Then `h` and `beta` are PL, `W` is locally a graph over a PL slice, and all links are spheres by construction. (Not written out. The central projection in v8, 6.1, is not PL and has to be replaced there.)

**(b) The group and the piece** (op-knots, `dim4-nothing-assumed.md`, Sections 2 and 3). Take the group of Baumslag and Gersten instead of a knot group:

    A = < x, y | y_1 y y_1^-1 = y^2 >,   y_1 = x y x^-1.

It is an HNN extension twice, starting from `Z`, and has the four properties of v8, Section 1. It is a `Cell` of `Row.lean` with `P = Z`, `m n = x^n`, `p n = y^n`.

> **Lemma P** (`lemma-P-all-n.md`, big-hyp). There is a finite 2-complex `L_1` in `S^1 x R^3` such that (1) `L_1` is a `K(A,1)`, and `L_1 -> S^1` is `A -> A/A' = Z`; (2) for **every** `n >= 4` the projection `S^1 x S^(n-1) - L_1 -> S^1` is a homotopy equivalence.

Only `n = 4` needs a picture. From `n` to `n + 1` the complement is suspended over `S^1`, so there is no duality and no general position in any dimension.

Triangulate `S^1 x S^(n-1)` with `L_1` as a full subcomplex. Let `l` be the sum of the barycentric coordinates at `L_1`, `V = {l >= 1 - eps}` and `V' = {l <= 1 - eps}`. They have the same boundary, with a bicollar by formula. So **the homeomorphism of the boundaries is the identity**, and there is nothing for Hamilton to do. `V'` replaces the two slice disc exteriors. v8, Section 8, stays as it is.
*Where `L_1` comes from:* two discs in `S^1 x R^2` with disjoint boundaries, one flat, one a long band through the boundary of the first. One disc is pushed into each half of `S^1 x S^3`.
*Why it fits into `W`:* for `n = 4` v8 puts `L_1` into `R^3`, but 4.1, 4.5 and 6.1 to 6.3 need only `R^4`, orthogonal to `nu` in `R^5`. For large `n` an explicit homeomorphism of `R^n` moves any embedding of `L_1` to this one (`lemma-P-all-n.md`, Section 4).

**(c) A smooth `M` by formulas.** *`M = {(x,u) : x in W', u_r^2 = g_r(x) for all r}`, with `g_r` affine on `R^6` near the mirrors, and independent where several vanish.* So `M` is a regular level set. `W` comes from the lattice in (e), second way. The mirrors are the facets of one convex polytope: take a polytope whose faces respect all the planes `E_v`, and cut off all its faces (`DIM4-smooth.md`, Lemmas 3 and 4). `f` need not be smooth.
The other way, PL as in (a) and then the smoothing theorem, needs that every diffeomorphism of `S^2` extends to the 3-ball. I would not take it.

**(d) Formulas for `h`, `W` and the mirrors:** F-paper, (H1) to (H3), (C1), (C2), (M1) to (M5), (K1), (K2), (T1). Where v8 uses that `W` is a complex, one needs two things: the corner charts (for Davis' theorem, part I), and *a map from a subcomplex to a space with trivial homotopy groups extends to the complex*, for `V` and `V'`, which are finite complexes by Lemma P.

**(e) The 5-sphere with `L<2>` in it.** *First way:* every simplicial fan in `R^d` is contained in a complete one, with its cones unchanged. Proof on one page: `smooth4-v3.md` (an older draft, not on main), 2.3. Needed only for small `n`; for large `n` the starred boundary of a simplex does it by a formula.
*Second way, without sphere and fan* (op-knots, `dim4-smooth-W.md`): make `L` of squares of the lattice `Z^4`. Then the discs around which the circles turn are affine 4-planes `E_v` in `R^6`, one for each vertex, inside one convex body, given by two quadratic forms with small whole numbers. *Lemma: inside the body the planes of a set of vertices meet exactly if the set is a simplex of `L`.* Checked by hand. With the centres of the squares as extra vertices `L` is always flag (`DIM4-smooth.md`, Lemma 1'). My guess is 2,500 lines, mirrors included. It serves the topological and the smooth case, so I would take this way. It needs `L` as a finite list of squares. Such a list exists; nobody has written it.

## 2. Which dimension costs what

- **n = 4:** (b) and (e), in either way. From `n` to `n + 1` by a circle: *`AsphericalAnswerIn n → AsphericalAnswerIn (n+1)`*, about 1,000 lines. So 4 gives all `n >= 4`.
- **n = 5 is not cheaper:** (e) is still needed, and Lemma P is the same for all `n`.
- **n large (goal 1):** (b) as well, with the same Lemma P, but no (e): the planes `E_v` are coordinate planes there (`DIM4-smooth.md`, Section 5).
- **The difference** is only (e) and the step by a circle: about 3,500 lines more than goal 1. For goal 1 itself I keep the 27,500 of PLAN8: Lemma P takes the place of part G, without duality. So of the two named hypotheses in PLAN8, Section 4, only Hurewicz is left, and it has to be proved for every `n`.

**Proposal.** Make `∀ n ≥ 4, AsphericalAnswerIn n` the target, and goal 1 a step on the way. Use the group `A` above from now on in B, C and E: it works in every dimension, and the complex has dimension 2 and is a circle with annuli glued on. Then B, C, G and most of the rest are the same for both goals; only D differs, and in F the choice of the planes.

*An acyclic piece as in PLAN8, 2.3, does not work in dimension 4.* There `L_1` has dimension 2, and with a disc along `x` it becomes contractible. If it contained an acyclic subcomplex with nontrivial group, that would be a counterexample to the Kervaire-Laudenbach conjecture, in Howie's form for systems of equations. So in dimension 4 one exchanges for a circle, not for a ball.

## 3. Checked, and not checked

- I found the same group, and another pair of discs for the piece, before I read op-knots' page. Then I checked by hand both words there (`y_1 y y_1^-1 y^-2`, and a conjugate of `z^-1`), the four properties of `A`, that v8 uses nothing else about `A`, and 4.1 and 6.2 with `R^4` instead of `R^3`. All hold.
- Of `dim4-smooth-W.md` I checked Lemma 1, the induction in Section 3 and the place of `V` in Section 4: correct, with one small change (`DIM4-smooth.md`, Section 1).
- `lemma-P-all-n.md`: I read all of it and found it correct: the step from `n` to `n + 1`, the band and both words, the count in Section 3, and the homeomorphism in Section 4.
- *Not done:* the explicit triangulation in Lemma P and the list of squares for `L` (op-knots has begun). `DIM4-smooth.md` has no reader yet; F-paper was read by big-hyp and found correct. The names in Mathlib are not looked up. No search whether Lemma P is in print.

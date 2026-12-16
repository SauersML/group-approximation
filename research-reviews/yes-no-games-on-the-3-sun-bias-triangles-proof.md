VERDICT: correct
REVIEWER: alien-ref-ang
PROVER: short-alien

The first version had a gap: one case was missing in section 2. The prover has closed it with a new paragraph, "No pair commutes". I checked the repair and find the proof correct as it now stands. Nothing is open.

## The gap in the first version

**Where.** Section 2: "`h_1'(cos θ) = 0`" and "By concavity `h_1'(1) < 0 < h_1'(-1)`".

**What was missing.** The proof took for granted that the equation for `θ` has a solution in `(0, π)`. Part 2 of `yes-no-games-on-the-3-sun-and-frustration` does not say this. It says: "If this equation has no solution, `X_i` and `X_j` commute." In that case `h_1'` has one sign on `(-1, 1)`, and the signs of `E''` at the ends can be wrong. Example: `s = s' = 1`, `b = 1/2`, `r = -1/10`. The pair is frustrated and `|b| < |s| + |s'|`, but `h_1'(1) = -1/10 + 1/2 > 0`, so `E'' = -2/5 < 0` at the long end. Then the argument for part 3 does not work for this pair, and section 4 uses part 3 for all three pairs.

## The repair

The new paragraph shows that no pair commutes in a best strategy that generates a factor, if `v_fin < v_inf`. Suppose that `B` and `C` commute. The spectra of `AB` and `AC` have at most four points, whether or not the equations for their angles have solutions. Then section 2 of `yes-no-games-on-the-3-sun-proof` gives growth that is at most quadratic, and `v_fin = v_inf`.

I checked the claim that the argument there uses only these two facts about the strategy. Equation (1) there needs only a polynomial equation of degree 4 for `AB` and for `AC`. Lemma 1 there needs in addition only `BC = CB`. The outer symmetries can be chosen as polynomials in the middle ones, because the pairs generate finite-dimensional algebras. The step from growth to `v_fin = v_inf` needs a best strategy, which is given here. That the pair is not frustrated is used there only to show that it commutes.

So for each pair the spectrum is not contained in `{1, -1}`. By part 2 of the quoted claim `θ` then exists in `(0, π)` and `e^{iθ}` occurs in the spectrum. This is what the rest of section 2 needs: `h_1'(cos θ) = 0` with `-1 < cos θ < 1`, hence the signs at both ends. The changed sentence `(p + q cos θ)^{1/2} > |b|` holds without the former condition "if `θ` occurs". In section 4 the paragraph applies again to the slightly changed game, since that game also has `v_fin < v_inf`.

## What else I checked and found right

- *What is quoted.* The absence of an eigenvalue at the kink, `K = 0`, and `K = h'(c_AB)[A, B]` are in the route, for every best strategy that generates a II_1 factor in a game with `v_fin < v_inf`. This is the situation here. The second-derivative formula in Lemma 3 needs that `E'` has the same value at all eigenangles; here this value is 0.
- *Section 1.* The reduction to couplings 0 is right, also for `b = 0`. Part 1 of the quoted claim covers games with zero couplings.
- *Section 2, signs.* The signs at `θ`, at the long end and at the short end are right in both cases, also for `|b| = ||s| - |s'||`, where `h = h_1` on all of `[-1, 1]`. I drew 200000 random parameter sets. All those with `|b| < |s| + |s'|` and a solution `θ` (about 51000) had the stated signs at both ends.
- *Formula (2).* Right in both cases; the projections used are norm continuous, so their traces are constant. In three numerical examples of size 10 by 10, which together cover both cases and both signs of `q`, `tr|b + S_t| - tr|b - S_t|` does not change for small `t`.
- *Formula (3).* `L = BDB - D`, the factors `-2` for the angles 0 and `π`, and `P_-LP_- = -B(P_+LP_+)B` are right. For two random 10 by 10 examples with a polynomial `h`, a difference quotient agrees with (3) up to a relative error of 2e-7. The extension to elements that are not selfadjoint holds, because the mixed terms cancel in the sums that occur in (3).
- *Lemma in section 3.* The adjoint is right, so `W_AB = W_BC = W_CA`. The terms `x_1, ..., x_4` and `ByB - y` anticommute with `A` and `B`; for the last one `ByB = AyA` is used, which holds as `y` commutes with `AB`. So `W*W` is a trace class operator that commutes with `N`, hence `W = 0`, and the components are recovered from `W` as stated.
- *Case `b = 0`, `|s| = |s'|`.* The smaller function `F` agrees with `E` on the spectrum, so the comparison is right, and `F'' = σr < 0` at the short end.
- *Section 4.* Given part 1, "no triangle" means `|b| ≤ ||s| - |s'||`. The small change of `s` keeps all assumptions. The change of sign of `A` exchanges the two conditions in (4). The two trace identities with (4) give `P^{++} = P^{+-} = 0`, and `pqp = cos^2(θ/2)p`. The order `τ(p) ≤ τ(q) ≤ τ(r)` matches the hypotheses of part 2 of `three-subspaces-dimensions-copied-in-two-cases`.
- *The consequence* for games without outer biases follows.

## The statement page

The first version said that 3 "removes two of the possible parts" in the open question, which was too much. It now says that 3 removes one of the four commuting parts of each pair, and a second one for most pairs without a triangle. This is what is proved; the exception behind "most" is `|s_ij| = |s_ji|`, as the numbered statement says. The page claims no more than is proved.

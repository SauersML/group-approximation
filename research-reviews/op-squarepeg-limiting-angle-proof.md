VERDICT: correct
REVIEWER: op-squarepeg-rev9
PROVER: op-squarepeg

Files read (sha1): proof 4d255ff3dc6f, statement 95946f751ba4. `op-squarepeg-tight-coils` and `op-squarepeg-liouville-regular` were taken as given; only their hypotheses were
checked. Method: every line re-derived by hand, no computation. No gap found; the remarks at the end concern the text of the statement.

**Checked.**
- *Polar equations.* `z' = (r' + i r phi') e^{i phi}`, `|z'| = 1`, so `cos chi = r'`, `sin chi = r|phi'|`. Right. `r, phi` are `C^1` since `z` is `C^1` in arc length and `z != 0`. `chi` does not
  depend on the parametrisation, and reversal gives `pi - chi`, so the hypothesis is the same for both directions of travel. Arc length up to `p` may be infinite; nothing uses that it is finite.
- *Case `chi_0 != pi/2`.* `cos chi_0 > 0` would make `r` increase near `p`, against `r -> 0`. Then `length <= 2r/|cos chi_0|`. Right. Covers `chi_0 = pi` (tangent arms, cusps, `r = e^{-theta^2}`), also if the arm has
  the exact radial direction infinitely often, or if `phi` reverses infinitely often: only `r'` is used.
- *Case `chi_0 = pi/2`.* `phi'` is continuous without zero. `|d log r/d phi| = |cot chi|` is bounded and `log r -> -oo`, so `phi` is unbounded, and monotone, so `phi -> oo`. `r` may oscillate; this is allowed.
- *Parameter `theta`.* `phi` is `C^1` with `phi' > 0`, so its inverse is `C^1`, and `g = r^2` is `C^1` in `theta`; `g'/g = 2 cot chi -> 0`. Right.
- *Sign.* `g(theta + 2 pi) = g(theta)` would give a double point of `J`. The difference is continuous on a half line, so its sign is constant; `+` contradicts `g > 0`, `g -> 0`. Right.
- *Coil statement.* Domain `[theta0, oo)`, `g > 0`, `C^1`, (1), (2), arm `sqrt(g) e^{i theta}`: all verified. It gives every `tau` in `(0, pi)`.
- *Shapes.* A rectangle with sides `a, b` has diagonal angle `2 arctan(b/a)` or `pi` minus this, so the angles in `(0, pi)` give all similarity classes (each class twice, except the square). Reflections preserve the class.
- *Compactness.* At `t0` in `F` both arms have finite length, and by continuity adding the point `p` adds no length. Finite subcover, so `J` is rectifiable; items 2 and 1 of the Liouville statement apply as quoted.
- *Forgotten cases.* `F` empty: the last step alone. Points of `F` close together: `F` is finite, shrink the neighbourhoods. One arm coiling suffices, nothing is assumed about the other.
- *Examples.* `d log r/d theta` is `-a/theta`, `-1/(theta log theta)`, `-c`: limits `chi_0 = pi/2, pi/2`, and `cot chi_0 = -c`. Right, for `c > 0`.

**Weakest point.** All the content is in the two quoted results: the second (Asano and Ike) is a preprint that was not checked here. The proof itself is routine.

**Wording to improve (statement file; none affects the proof).**
1. "the two arms at `p` may behave differently" misleads. If one arm winds infinitely often, the other is trapped between its turns; comparing `log r` with the angle shows that both arms, run towards `p`, have
   the same limiting angle, and for `chi_0 = pi/2` both lengths are finite or both infinite. Say "no relation between the two arms is assumed", or drop it.
2. "Not covered" is inexact. Arms of finite length are always covered; arms whose radius turns back infinitely often are covered if `chi_0 = pi/2`, and arms whose polar angle turns back are covered if `chi_0 = pi`.
   Better: "arms of infinite length whose angle to the radius has no limit, and infinite wild sets". The proof also gives, at no cost, the version "each side of each `t0` has finite length or a limiting angle".
3. Examples: say "piecewise `C^1` curves with non-zero velocity", with one-sided limits of the direction at cusps and corners; replace "as long as the direction settles" by "as long as the angle to the radius has a limit".
4. The list "along a tangent, along a spiral of any pitch, or winding ever more tightly" omits arms with `chi_0 = pi` that wind for ever, such as `r = e^{-theta^2}`; they are covered.
5. Literature: Theorem 1.13 of Jandhyala (text in `zen/j.txt`) also needs a "power turning bound" (`diam z([r1,r2]) <= C|z(r1)-z(r2)|^alpha`) on the arms. The description should mention it.
6. Proof, first line of the conclusion: add "and the point `p` itself adds no length, by continuity".

Edited wording checked: statement 702db2fae1a5, proof unchanged. Right, except "and infinite wild sets" in "Not covered": a curve of finite length with an infinite wild set is covered; say "and infinitely many points without a neighbourhood of finite length".

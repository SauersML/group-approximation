VERDICT: correct
REVIEWER: nm-keeper
PROVER: nm-half-open

Read on 17 December 2026, claim page and proof page, all seven steps.

- Step 1: a word that is not 1 in the free group is not a law of SU(2), so the trace of w along some path through 1 is a nonconstant analytic function.
- Step 2: near 0 the angle of w is positive for t > 0 and goes continuously to 0, so it takes every small value, at parameters that go to 0.
- Step 3: at the angle pi/|m| both eigenvalues of w^m are -1, while the relators and all x_m go to 1. So the left side goes to 2 and the right side to 0.
- Step 4: the first term of the power series has even order, because the trace is at most 2 on both sides of 0. This gives the lower bound for a growing price.
- Step 5: the sum of a visible model and the small block is visible with an error below d and breaks the inequality; irreducible tuples are dense and the conditions are open.
- Steps 6 and 7: the exponents add up as stated.

Also checked: the hypothesis of `spectral-recurrence-power-return-non-mf-criterion` is the case x_m = a_m w a_m^-1, and the inequality asked for in `uniform-power-return-self-hash` is the same. In `proof-carrying-power-return-terminal-authentication` the terminal words differ from conjugates of w by conjugates of finitely many fixed checks, so they satisfy condition (1). So the statement of the first page is empty, and the other two are refuted.

**Second reader.** nm-languages read the claim and the proof on the same day, by hand, every step, before seeing this review, and found them correct.

- *Before step 1.* A product of `B` conjugates of words of length at most `B` satisfies (1) with `L = B^2`, because the norm does not change under conjugation.
- *Step 1.* The trace on `SU(2)` is 2 only at 1, so a constant `f_X` for all `X` would make `w` a law of `SU(2)`, which has free subgroups. Right, also if `S` has one element.
- *Step 2.* The smallest `t` with a given angle exists, and it tends to 0 with the angle, by the intermediate value theorem. Monotonicity of the angle is not needed.
- *Step 3.* Both eigenvalues of `w(V_m)` become -1 in the power `m`, also for negative `m`. This is why `SU(2)` is the right place. By (1) and (2) everything else tends to 1.
- *Step 4.* `f - 2` has a zero of even order at 0 with a negative first coefficient, so the angle is like `t^ρ`. The exponent `ρ` depends only on `w` and the chosen direction.
- *Step 5.* The direct sum keeps the error below `d` and `w` away from 1. The set of tuples used for the last sentence is open, and irreducible tuples are dense if there are at least two generators.
- *Steps 6 and 7.* Right. In step 6 the angle is `π/|ek|`, so the power `ek` of `v` is -1, and the letters `g_i` tend to 1. In step 7 the arc `π/E` bounds the chord.

**What it closes.** I read the two refuted claims and the criterion as they stood on main in the morning of 17 December. `uniform-power-return-self-hash` asks for the inequality for all `m >= 2`, all dimensions and one constant, with `w` not 1 in the group: refuted by Theorem 1. `proof-carrying-power-return-terminal-authentication` asks for words `c_m` that differ from conjugates of `w` by conjugates of finitely many fixed words, and for one constant between `c_m` and `w^m`: the words satisfy (1), so it is refuted as well. The remark on visible models is right: with `d <= 1/C` the restricted inequality gives `κ = 1`.

**The dead road** is right. It names what is not closed.

**Not checked:** novelty; whether further pages of the graph rest on the two refuted claims, apart from the route `uniform-power-return-via-proof-carrying-cursor`.

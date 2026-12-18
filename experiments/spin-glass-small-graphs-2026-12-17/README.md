# Small exact tests for the symmetric Ising spin glass

**Status (17 December 2026).** `exact_pm.py` is an exact computation and settles its question for graphs with at most 5 points and couplings `+-J` of one strength. Everything else is a search with rounding and proves nothing. `sg.c` has never been run.

Question behind them: has the Edwards-Anderson model on `Z^d` (independent couplings with a symmetric law) a phase transition at low temperature, in some finite dimension?

`n` spins, every pair `e` has a coupling with an independent fair sign and a fixed strength, `u_e = tanh(beta |J_e|)`, `tau_e = u_e^2`. `E` is the mean over the signs, `G(a,b) = E <s_a s_b>^2`.

If all couplings at one point `0` change their sign, `<s_0 s_x>` changes its sign. So its expansion in the signs of the star of `0` has odd degrees only. The part of degree one gives a lower bound
for `G(0,x)`, and the Poincare inequality gives an upper bound, both in terms of the graph without `0`. The tests ask which clean inequalities of this kind are true.

- `sg.c`: exact means over all signs and spins, climbing over the strengths. Eleven ratios, listed at the top of the file.
- `run1.sh`: compiles it and runs all tests for 3 to 6 points.
- `exact_pm.py N`: is `E <s_0 s_x>^2 <= E N^2 / E Zhat^2`, the ferromagnet with `tanh K = u^2`? One strength `u` for all edges, all graphs on `N` points, all `u` in (0,1) at once, integers only.
  Result: `N = 3`: 4 cases, 3 equal, 1 strict. `N = 4`: 21 cases, 11 equal, 10 strict. `N = 5`: 124 cases, 40 equal, 84 strict. No violation, nothing undecided, and the interval never had to be split.
- `brute_check.py`: sums over all signs and spins with fractions and compares; 39 of 39 differences are the same fraction. Also 600 random choices of strengths on 4 points and 12 on 5 points: no violation.
- `climb.c`, `climb_all.sh`: a different strength on each edge, 4 and 5 points, doubles. The same comparison and the one-step inequality `G(0,x) <= sum_v u_{0v}^2 G'(v,x)` (`G'`: without the point 0).
  1,500 climbs on 4 points and 160 on 5 points for each: none above 1. The largest ratios sit in a corner where the edge `0x` is strong and all others are as weak as allowed; there the ratio tends to 1.
- `triple.c`, `triple_all.sh`: `m, b, c` the three correlations of three points. `E mbc > 0` in all climbs on 3 to 5 points. `E mbc >= E m^2 c^2` is false: ratio 1.06 on the triangle.
- `peredge.c`, `peredge_all.sh`: exact, a separate `tau_e` for every edge, and every flip pattern `h` for itself: `E N^2 - E N(x)^2 Z(hx)^2 / Z(x)^2`. Only coefficients `>= 0` in `tau_e, 1 - tau_e` on the triangle, the square,
  the square with a diagonal and all six edges on 4 points (1,000,000 coefficients for each `h`).
- `flip_check.py`: the same with fractions over all signs and spins, 3,840 cases on 4 points, none negative. `flip.c`: search with rounding on 4 and 5 points, also with four marked points; no violation.
- `chord.c`: the difference is not above the straight line between removing and contracting an edge (false on the triangle), so that induction fails.
- `check_attempts.py`: the examples of attempts 7 and 9 and the lemma on weights `Zhat^n`, `n >= 2`, with fractions.
- `exact6.py N STATE SECONDS`: as `exact_pm.py`, fast enough for 6 points, only graphs that do not split; goes on where it stopped. `exact6_control.py N`: with the glass side 2 % larger every graph must fail, and does.
  `N = 3, 4, 5`: 2, 8, 48 graphs, no violation. `N = 6`: 468 graphs, 467 strict, 1 equal, no violation; 11 seconds.
- `two-cycles.md`: proof of the flip inequality for graphs with at most two independent cycles. `two_cycles_check.py`: each of its steps with fractions at 3,000 random points, and the walk form against all six edges on 4 points.
- `check_road.py`: the mean square is not monotone in the strengths (4/5 alone: 0.64, with a second way 1/2: 0.5561); the exponent 2 is sharp; two other forms of the flip inequality; the bound `1 - E tanh^2 <= 0.8/beta` for one bond.
- `group-form.md`: the flip inequality as a statement about walks on `(Z/2)^r`; what is proved, what failed, what is missing. `group_check.py`: its identities with fractions.
- `walk2.c`, `walk2_check.py`: the reduced sum `T(y)`, no violation for `r <= 4` (the negative values of `walk2.c` for `r = 4` are rounding, see the check). `cov.c`: each power of `t` for itself, false; with `-DVAR`: the coefficients `T_j`, no violation.
- `level.c`, `level_check.py`: the form level by level, false for `r = 3` (exact example); `T_j` at random points.
- `walk.c`, `walk_all.sh`: the walk form on `(Z/2)^r` with all possible steps, `r <= 4`, search with rounding: no violation.
- `orbits.c`, `orbits_check.py`: all steps of sign `-1` in one direction: the parts of the single orbits. The orbits other than that of 0 can be negative and nearly cancel it; the sum stays positive.
- `beyond_check.py`: the proof for the orbit of 0 and an exact example against positive definiteness on the quotient, with fractions. `twist.c`, `twist_all.sh`: the search that found it.
- `bern.c`, `bern_all.sh`: exact, `r = 3`, `T_0` cleared of denominators, four signed steps: 417 choices, all coefficients `>= 0`. With `ctl` a false statement, which does show negative ones.
- `bern2.c`, `bern2_all.sh`: the same with all signed steps at once, two to four of them as variables, rounding with an error bound: no negative coefficient for `r <= 4`; the false statement has some in 7 of 600 trials.
- `overlap_check.py`: fact 9, the site overlap of copies for slightly different couplings, with fractions on three graphs; no value above the bound.
- `wall_check.c`: fact 10, near ties along a wall, on three small graphs; spins summed completely, couplings sampled, with standard errors. No violation; for one bond and `t = 1` nearly an equality.
- `planted.c`, `planted_all.sh`, `planted_check.py`: is the mean of `<s_0 s_x>^2` for fair signs at most that for signs with weight `Zhat`? No violation on 3 to 5 points (search with rounding, with a control), and yes at five exact points of the graph of attempt 5.
- `temps.py`: the temperatures that the mean over `h` would give for couplings `+-1`.
- `threshold.c`: from which `n` on is the mean of `<s_0 s_x>^2` with weight `Zhat^n` above the one for fair signs? On 4 points somewhere between 0.25 and 0.5.
- `bridge.md`, `bridge_check.py`: proof of the same order for all graphs that have no minor `W_4` once the bond `0x` is added; its steps at 150,000 random strengths.
- `three-cycles.md`: proof that the mean of `<s_0 s_x>^2` for fair signs is at most the planted one on every graph with at most three independent cycles. `three_cycles.c`, `three_cycles.sh`: its exact computation for five graphs, 139 million coefficients, none negative, with a control. `three_cycles_check.py`: its formula against sums over all signs and spins.
- `five_bonds.py`: exact counterexamples when some products of signs are fixed, and for `<s_S>` with its sign. `steps_check.py`: exact counterexample for interactions of more than two spins and `|g|`.
- `grid.c`, `grid_all.sh`: the same comparison on full grids of strengths on 5 points: true for the powers 1 to 6 of `|<s_0 s_x>|`, false for some convex functions on the wheel without a rim bond. `wheel_exact.py`: an exact example.
- `noise_steps.py`: exact test of the condition that the argument with two noise steps needs, for bonds side by side; it fails from four bonds on (attempt 20 on the page on fair and planted signs).
- `gridflip.c`, `gridflip_all.sh`: the flip inequality on the same grids and for few random steps on `(Z/2)^r`, `r <= 5`, no violation, with a control that fails often; and the comparison of fair and planted signs for squares with general steps, no violation.
- `convex.c`: the same for all increasing convex functions of `|<s_0 s_x>|` and `n = 1`: no violation on 3 to 5 points, with a control (on 5 points it missed the one that `grid.c` finds); and the threshold `1 - 2^-k` for `k` double bonds in series.

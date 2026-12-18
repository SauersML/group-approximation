# Fleming-Viot particles in a narrow wedge

Programs that belong to attempt 14 on the page `fleming-viot-particles-in-plane-lipschitz-domains`.

Three particles move between two walls. When one hits a wall it is reborn at the place of one of the other two. Is the chance that all particles in the end descend from particle 1 a concave function of the starting point of particle 1?
If so, three particles move away from the tip of a wedge whose opening is small enough (to first order in the opening). It would say nothing about wider wedges. `wedge2d.py` and `outward.py` are about wedges of a fixed opening, up to 360 degrees.

`bounds_ball.py` is part of a proof, and `bounds.c` is a second check of the same step; both are described first.
All other programs solve exact linear equations for chains with few sites, in floating point unless it says otherwise; `bounds.py` also evaluates integrals on a grid. These others are tests, not proofs.
Coarse chains are misleading here: a related sign looked right up to 12 sites and was wrong from 14 on.

## `bounds_ball.py`

Proves the two inequalities in section 7 of `fleming-viot-three-particles-avoid-narrow-corners-proof`, about the lifetime of one Brownian motion in an interval. With them the number `S̄_3` on that page is positive, and three particles never all run into a corner that is narrow enough.
It bounds the integrals on boxes and time cells, not at points. All functions are computed in ball arithmetic (Arb), the long sums in double arithmetic with a proved bound for their rounding.

Run: `python3 bounds_ball.py .01 .01 64` (needs python-flint and numpy; a fourth number sets the number of processes). It ends with `BOTH INEQUALITIES PROVED` or with `NOT PROVED with these parameters`.

Result (17 December 2026, 79 seconds on a cluster node, `bounds_ball.log`): both inequalities proved.

* Inequality (3): the left side is at least `0.02305 ∫ a f_y f_z ds` on all 245,252 boxes and at least `0.05743 ∫ a f_y f_z ds` at the corner.
* The integral: at least `1.14308`; more than `1.088868` is needed.
* Control runs with `B = 1.375`, and with `S0 = 2.0`, must end with `NOT PROVED`, and they do (18 December 2026, `bounds_ball_controls.log`). With `B = 1.375` inequality (3) is not proved on 10,781 boxes and at the corner. With `S0 = 2.0` the integral only reaches `0.87104`; the corner is not proved either, because the error bound there becomes useless for such a large `S0`.

## `bounds.c`

The same two inequalities by another author, with slightly different numbers in the function `a`, in floating point with safety margins. So it is a check and not a proof.

Run: `cc -O3 -o bounds bounds.c -lm`, then `./bounds prove 1.1 0.025`.

Result (17 December 2026): `0.02899`, `0.08323` and `1.18627`, so both inequalities hold with room to spare. With `./bounds prove 1.4 0.025 .01 .01 48` it finds no proof, as it must: at two equal places close to a wall nothing above `4/3` is possible.

## `concavity.py`

One positive value of `largest L_xW` that stays when `n` grows refutes the statement.

Run: `python3 concavity.py 3 5 9 15 21 29 37 51 75 101` (needs numpy).

Result (17 December 2026): no counterexample on any of these ten chains.

* `L_xW` is negative at all places. The value nearest to 0 is `-0.01682` for `n = 101`; there `x` is in the middle and `z` next to a wall, where `W` is close to 1, so this value goes to 0 when `n` grows. With both survivors in the middle the value is `-0.158`.
* The rest is at most `0.1097` of the main part for `n = 101`; for `n = 21` to `101` this number stays between `0.109` and `0.110`.
* No `D_λ(x;z)` is below `-1e-9`, for `λ = 1/4, 1/2, 3/4, 1`.
* Check: for `n = 3` the program gives `0.403846153846`, by hand `21/52`.

## `kernel.py`

A step towards a proof. `D` solves `D = D0 + A D` with an explicit kernel `A` and `D0 > 0`. If the positive and the negative part of `A`, both measured against `D0`, add up to at most 1, then `D ≥ 0`, and the statement follows for the chain.
The program measures these two numbers (`up`, `down`).

Run: `python3 kernel.py 3 5 9 15 21 29 41 61 81 121` (needs numpy).

Result (17 December 2026): this simple condition holds for `n = 3, 5, 9` and fails for all longer chains tried. `down` is about `0.25`, but `up` grows with `n` (`3.58` for `n = 121`), because near the wall `D(x;z)` grows like `1/x` and `D0` does not.
`D` itself is positive on all ten chains; the smallest value of `D/D0` grows from `0.654` for `n = 3` to `0.7124` for `n = 121`.

## `bounds.py`

Looks for a better upper bound `phi` in place of a multiple of `D0`, on chains and, from closed formulas, on the half-line. The two conditions that `phi` has to satisfy are written at the top of the program.

Run: `python3 bounds.py 9 15 21 29 41 61 81 121` (needs numpy).

Result (17 December 2026): the best upper bound `phi*` is at most `0.385` times `psi` on the longer chains, so `psi` has the right shape. But `A^- phi* / D0` is `1.03` for `n = 121`, next to the wall, so this way does not give `D ≥ 0` there:
the lower bound has to grow like `1/x` near the wall as well. Not carried further.

## `families.py`

The same question for any number of particles and for whole families: does the chance of a family to win ever rise when this family alone gets older? For a narrow wedge a "no" is enough, with any number of particles, to first order in the opening.

Run: `python3 families.py 1 60` (needs numpy; the second number is the time in seconds for each kind of random chain).

Result for the chains that belong to the wedge (17 December 2026): never, for `N = 3` (up to 27 sites), `N = 4` (up to 13), `N = 5` (up to 9), `N = 6, 7` (up to 5) and `N = 8` (3 sites), for every family of at most `N/2` particles and every state. Larger families follow, since the chances add up to 1 and nothing changes when all particles get older together.
A first version drew random rates in floating point; for rates as far apart as `1/1000` and `1000` its numbers were useless. The random chains are now calculated in exact fractions.

Result for random birth-death chains that are killed only at state 1 (17 December 2026, signs exact):

| particles | states | chains | chains on which some family gains |
| --- | --- | --- | --- |
| 3 | 2 to 5 | 790,556 | 0 |
| 4 | 2 to 4 | 267,918 | 8 |
| 5 | 2 or 3 | 145,138 | 1 |
| 6 | 2 or 3 | 58,674 | 0 |

So for four and more particles the answer "never" is not a property of all such chains, and a proof has to use the rates of the wedge chain. The largest gain for `N = 4`: rates up `6.252` from 1 and `0.002` from 2, down `5.563` from 2 and `0.979` from 3, killing `345.881`; particle 1 at 1, the others at 1, 3, 3. Particle 1 gains there at the rate `0.0020`.
All nine cases have 3 states and rates drawn between `1/1000` and `1000`; with rates between `1/30` and `30` there was none.

## `posdef.py`

Exact fractions, three particles. Tests an idea for a proof: is the kernel `K_z(x,y) = 1 - V(x,z) - V(y,z) + w_3(x,y;z)` positive definite in the two rivals?

Run: `python3 posdef.py 6 1 5` (no numpy).

Result (17 December 2026): the idea fails. The kernel is positive definite for the wedge chain with up to 11 sites, but not for many other birth-death chains, already with 3 states.
What did hold in all of about 17,000 random birth-death chains with 2 to 5 states: two particles of one family do better when they move independently than when they move together. For four particles this is false in general, also when only state 1 kills: rates `0.046` up from 1 and from 2, `59.079` from 2 to 1, `6.574` from 3 to 2, killing `288.71`; two particles of one family at 1 and the other two at 3. There moving apart costs the family `0.00243` (exact sign, `anychain.py`). A family still does not gain by getting older on this chain.

## `anychain.py`

Exact fractions. Searches among arbitrary killed Markov chains for counterexamples to three statements: a family does not gain by getting older (`aging`); two members of a family at the same place do better when they move independently (`twins`);
a mixed pair is at least as good as the average of the two pairs of twins (`pair`). If `twins` holds for all families on a chain, then so does `aging`.

Run: `python3 anychain.py 90` (no numpy; the number is the time in seconds for each climb).

Known before the first long run: for `N = 4` the first statement is false in general. Take the states 1, 3, 2 in a line, with rates `0.008` between 1 and 3 and `18.572` between 3 and 2, and killing at the rates `0.419`, `446.016`, `0.002` at 1, 2, 3.
Particle 1 is at 2, the others are at 1, 1, 2. Then particle 1 gains by getting older, at the rate `0.000209`. Here all three states kill. In the chain of a wedge only the end does; but that alone does not save the statement, see `families.py`.

## `wedge2d.py`

Three particles in a wedge of fixed opening, as a random walk on a grid in `log r` and the angle. If a family of one never gains by getting older, three particles do not run into the tip, for this opening and from every start.

Run: `python3 wedge2d.py` (needs numpy).

Result (17 December 2026), for openings of 18, 45, 90, 135, 180, 270 and 360 degrees and for the interval, on five grids each with up to 220 places: no counterexample. `L_xA` is negative and `D(x;z)` is positive in every state.
The pair inequality `Q(x,y;z) ≥ 0` holds for the interval only. In every wedge that was tried it fails in some states, also away from the ends of the grid, by up to `0.014`. So it cannot be a step of a proof for wedges.

## `outward.py`

The same grids. Does the chance of a particle to win fall when it is moved outwards? If never, that is already enough. Then the same question for explicit weights that use only the lifetimes of one particle.

Run: `python3 outward.py` (needs numpy).

Result (17 December 2026): it never falls, in any state, for nine openings from 18 to 360 degrees and for the interval. For the explicit weights with `β = 0.8` the mean gain from one death to the next is positive for all pairs away from the ends of the grid, for 30, 45, 60 and 90 degrees on both grids.
For `β = 0.5` and `β = 1` the coarser grid shows no wrong sign at 30 and 45 degrees, but the finer one does. By hand: next to a wall every constant `β` gives a wrong sign, in every wedge. The first sites of these grids are too far from the wall to show it. So these weights do not give a proof.

## `lifetimes.py`

Finer grids, up to 2,200 places, for the explicit weights only, and a linear program for the best mixture of five kinds of weights. Not run, and not needed any more: all five are wrong next to a wall, for the same reason.

## `speed.py`

The number `S̄_N` of the page `fleming-viot-three-particles-avoid-narrow-corners` for more particles, on chains, by two sparse linear systems. If `S̄_N > 0`, then `N` particles never all run into a corner that is narrow enough.

Run: `python3 speed.py` (needs numpy and scipy; 37 seconds). Output: `speed.log`.

Result (18 December 2026), each time for the longest chain tried:

| `N` | sites across | `S̄_N` | smallest `S` over all states |
| --- | --- | --- | --- |
| 2 | 39 | 1.0000 | 0.133 |
| 3 | 43 | 1.8671 | 0.423 |
| 4 | 19 | 2.7710 | 1.344 |
| 5 | 13 | 3.6959 | 2.222 |
| 6 | 11 | 4.6266 | 3.122 |
| 7 | 9 | 5.5710 | 4.166 |
| 8 | 7 | 6.5396 | 5.364 |
| 10 | 5 | 8.5095 | 7.692 |
| 12 | 5 | 10.3990 | 9.556 |
| 16 | 3 | 14.5841 | 14.301 |
| 20 | 3 | 18.4663 | 18.178 |
| 30 | 3 | 28.1718 | 27.877 |

So `S` is positive in every state, not only on average, and no family gains by getting older in any state. The longer chains here are still short, and the warning about coarse chains at the top applies. A rough calculation for large `N` gives `S̄_N/N → 3π²/32 = 0.9253` for the Brownian motion and `0.9706` for three sites; the values for three sites agree with that.

## `order.py`

The same chains, written separately. It looks at single states: does a family win more often when a member moves inwards (`up`) or does not die (`dead`), do two members gain less together than one by one (`twin`, `cross`), and is the chance of a particle a positive definite kernel in two rivals (`eig`)?

Run: `python3 order.py` (needs numpy and scipy; 17 seconds). Output: `order.log`.

Result (18 December 2026): all five hold in every state, up to rounding, for `N = 3` to `8`, `10`, `14`, `20` and `30`. For `N = 2` only `up` and `dead` make sense, and they hold. `posdef.py` and `anychain.py` show that some of them fail on other chains, so a proof has to use the chain of the wedge.

## `velocity.py`

`N` particles in a wedge of any opening, as a random simulation on a grid in `log r` and the angle: how fast does the cloud move away from the tip, on average?

Run: `python3 velocity.py` (needs numpy; 45 minutes on 8 processors). Output: `velocity.log`.

Result (18 December 2026): outwards in every case, for `N = 2, 3, 4, 5, 6, 8, 12, 20` and openings of 10, 20, 45, 90, 135, 180, 270 and 360 degrees, on grids with 4 and 8 steps from the wall to the middle (16 for some). Every speed is at least 280 standard errors above 0. For equal clocks, where it must be 0, it is 0 within 1.3 standard errors. This is a simulation and proves nothing.

## `halfline.py`

Next to a wall the weights have to agree with the true chance for three particles on the half-line. This program solves the equation for that chance and calculates the only weight function of two lifetimes that is possible there. Is it increasing, with values in `[0,1]`?

Run: `python3 halfline.py` (needs numpy). Not run yet.

## `frozen.py`

For narrow wedges. Three particles on an interval, with sites that get denser towards the walls: how strictly does a family win more often when its clock runs slower, compared with the second derivatives in the clocks?

Run: `python3 frozen.py` (needs numpy). Not run yet.

## `remainder.c`

How large the error term in attempt 15 on the plane page may be, in the limit of narrow wedges; floating point at single states, no proof; 4 seconds. Output: `remainder.log`.

## Other programs

`lottery.py`, `positivity.py`, `relform.py` and `supersolution.py` have not been run yet. Their first lines say what they test. `positivity.py` needs sympy and `relform.py` needs mpmath.

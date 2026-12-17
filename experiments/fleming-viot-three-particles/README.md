# Fleming-Viot particles in a narrow wedge

Programs that belong to attempt 14 on the page `fleming-viot-particles-in-plane-lipschitz-domains`.

Three particles move between two walls. When one hits a wall it is reborn at the place of one of the other two. Is the chance that all particles in the end descend from particle 1 a concave function of the starting point of particle 1?
If so, three particles move away from the tip of a wedge whose opening is small enough (to first order in the opening). It would say nothing about wider wedges.

All programs solve exact linear equations for chains with few sites, in floating point unless it says otherwise; `bounds.py` also evaluates integrals on a grid. They are tests, not proofs.
Coarse chains are misleading here: a related sign looked right up to 12 sites and was wrong from 14 on.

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
Particle 1 is at 2, the others are at 1, 1, 2. Then particle 1 gains by getting older, at the rate `0.000209`. Here all three states kill. In the chain of a wedge only the end does.

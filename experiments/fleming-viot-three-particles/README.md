# Three Fleming-Viot particles in a narrow wedge

Three programs that belong to attempt 14 on the page `fleming-viot-particles-in-plane-lipschitz-domains`.

Three particles move between two walls. When one hits a wall it is reborn at the place of one of the other two. Is the chance that all particles in the end descend from particle 1 a concave function of the starting point of particle 1?
If so, three particles move away from the tip of a wedge whose opening is small enough (to first order in the opening). It would say nothing about wider wedges.

They work with exact linear equations for a chain of `n` sites, solved by iteration in floating point; `bounds.py` also evaluates integrals on the half-line on a grid. All three are tests, not proofs.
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

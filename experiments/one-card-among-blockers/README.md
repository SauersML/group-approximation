# One card among blockers on the 3-regular tree

A full deck lies on a large random 3-regular graph, one card on each place, and linked places exchange their cards at random moments. Does it become random abruptly, at the time `t_rel log N`? This is open for small degree. We have a plan for a proof. It is not finished, and parts of it have not been read by anybody else. These programs measure the one number on which it depends for a full deck. They are tests, not proofs.

## The number

Every link rings at rate `1/3`, and a ring exchanges what is on its two ends. A share `1-u` of the places carries blockers, the others are free. All paths of the blockers are known; the clocks on links between two free places are not. How fast does our knowledge of the place of one more card fade? The chance to guess its place at time `t` falls like `exp(-h(u) t)`. We want `h(u)` for small `u`.

* `h(1) = log(2)/3 = 0.23105`, by hand. `h(u)` goes to 0 for `u -> 0`.
* `ball.c` follows the card for a long time and keeps the places within distance `r`. Its rate `h_r(u)` should come down to `h(u)` when `r` grows.
* `tree.c` is an independent check on a fixed tree. It prints the entropy `H(t)`; the mean of `H(t)-H(t-1)` comes down to `h(u)` when `t` grows. So both programs approach `h(u)` from above: they can rule the plan out, but they cannot prove it.

## Forecast, written before the first run (17 December 2026)

* **What the plan needs.** The gap of one card is `0.0572`. Let `y N` be the number of cards on which a function of the deck depends. For all `y` up to 1 there must be a `sigma` between 0 and 1 with

      integral over u from 1-y to 1 of (1 - sigma h(u)/0.0572)_+   <   2 (1-sigma) · y · (energy per card and gap).

  The energy per card and gap is at least `0.058` for `y = 1` by what we can prove. With `sigma = 1/2`, a share `u` with `h(u) >= 0.1144` costs nothing. If `h(u)` were `a u` until it reaches `0.1144`, the condition for `y = 1` would be `a > 0.98`.
* **What I expect.** `h(0.05)` about `0.06`, `h(0.1)` about `0.11`, `h(0.2)` about `0.16`. For `y = 1` the left side would then be about `0.05`, just enough. This is a guess, only a little better than even odds.
* **When the plan is dead.** If the last line of the count says "NOT enough" with the measured values at radius 14, the plan cannot give the full deck for degree 3 with the present energy bound. As a rule of thumb: `h(0.05)` below `0.045` together with `h(0.1)` below `0.09`. Decks with a fixed share of blank cards are a separate question: they need `h(u) >= 0.1144` only for the shares `u` that really occur.

## Run

`python3 run.py test` takes a few minutes: `u = 1` against `log(2)/3`, the rates at which the card moves against `1` and `u`, and both methods for `u = 0.3`.

`python3 run.py full` takes about an hour on four processors: twelve values of `u`, the radii 10, 12 and 14, one run with half the time step, and then the count above.

## Results

None yet.

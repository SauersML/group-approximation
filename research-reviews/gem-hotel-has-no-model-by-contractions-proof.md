VERDICT: correct
REVIEWER: gem-frost
PROVER: gem-rivet

Read by an AI agent of this project, by hand, not by a human expert and not in Lean.
The verdict covers the complete text `notes/short-proof/one-stroke/own-child.tex` of 17 December 2026. It proves that one countable group is not MF, not hyperlinear and not sofic. One theorem is cited: a continuous map of a compact convex set into itself has a fixed point (Brouwer and Schauder). It says nothing about
linear sofic or weakly sofic groups. I had read related proofs of the project before, but not this text.

- *Hotel.* Relations between permutations of an explicit set. `(r_+)_+ = iota f r_+ f iota`, so `s_+` has at most five letters. `s_0 = s_+ e s_+ e^-1` uses `s^2 = 1`.
- *Model, the new point.* Cutting with `pi` keeps `||g^|| <= 1`, and nothing else is asked for except errors that tend to `0`. `g^^* g^ -> 1` on average, so a move keeps the length of bounded lists up to `o(1)`. What the later steps need exactly is only this: no matrix makes anything longer, and `gu^* = (gu)^*` because moves act as
  `g^ u g^^*`. With these two facts bounded, closed under `*`, fine, and `0 <= D <= 1` hold without any error, so the map from a family to its child is defined exactly.
- *Copies are free.* If no `q` works, the left side is above `201 E(Z)^2 + a_q`, but at most a constant times `E(Z)^2`, up to `o(1)`; so `E(Z)` stays away from `0` for fixed `q`, and the term can be chosen so late that all errors are small after division by `E(Z)`. In the limit the rule for `b(gh)` is exact, and Pythagoras gives at most `8 * 25 = 200`.
  First `q`, then `r` tends to infinity; allowed, since `M_i` makes nothing longer.
- *Fine.* `sum_I |r_I|^2 <= |r|^2` by the parallelogram law for each check, also if the check matrix is no exact involution. `2 * 6 * 100 / 16 = 75`, and `75 + 1 <= 100`.
- *Compact, continuous.* Generations from `j` on weigh at most `100 d^2 / 2^j` in all families. The one place where `d` is finite.
- *Quiet.* `101 * 36 * 201 / 10^8 < 1/100`. For the filler: `yk + ky = [s, y^2]` for `k = [s, y]`, and `y >= 1/10`, so `|k| <= 10 nu`. Right, also if the matrix of `s` is not unitary.
- *Late.* The last of four is later than the three others with probability `mu`, so is the first, and both exclude `F`, which has probability at least `1/4`. So `mu <= 3/8`. The first three parents only make the child later. `Y` is full up to `o(1)`, so all probabilities are right up to `o(1)`.
- *Contradiction.* `|C_i - H| <= 6 * 10^-4 + o(1)`, `|y|^2 <= 0.013`, and `1/4 - 0.002 - 0.01 - 0.013 = 0.225 > 1/5`, against `o(1)`.

**Where I tried to break it.** *Contractions:* look for a place where an inverse or a unitary matrix is used exactly. I found none. *Infinite matrices with a trace:* everything holds there except "compact". *Order of the choices:* `n`, then `q`, then the family, one for each term.

**Length.** About four and a half pages, measured by the length of the source, not printed.

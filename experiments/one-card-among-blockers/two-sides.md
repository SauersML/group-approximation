# The same number from both sides

`ball.c` and `tree.c` in this folder come down to `h(u)` from above, so they can rule the plan in `README.md` out but never support it. `tree_entropy2.c` also gives a number that ends up below `h(u)`. The process is the one described in `README.md`: one card among blockers on the 3-regular tree, every link rings at rate `1/3`, a share `u` of the places is free, and all paths of the blockers are known.

## Two numbers

Let `q` be the law of the card at time `t`, given the blockers. At time `s` draw a place `z` from this law and follow a second law `p` that starts there, with the same blockers.

* **Upper side.** `D(t)`, the sum of `p log(p/q)`. Its mean is at least `s h(u)` for every `t`. The slope of the entropy of `q` is an upper side, too: by stationarity the entropy is concave in `t`, so every slope at a finite time is at least `h(u)`.
* **Lower side.** `D_R(t)`, the same sum after all places below level `R` have been put together with their ancestor at level `R`. The limit of its mean for `t` to infinity is at most `s h(u)`, because the branch at level `R` in which the card ends up is determined by its path after time `t`, for every `t`. At a finite `t` there is an error from mass that can still change its branch. It is judged by the mass above level `R+2` (`top10`, `top6`) and by comparing two times.

The tree has 16 levels. `leaf` is the mass of `q` on its last two levels. Where it is not small, `D` and the entropy are not to be used.

These two inequalities were derived by hand by the AI agent who wrote the program. Nobody else has checked them.

## Forecast, filed before any run (17 December 2026)

The author filed two short texts at 5:50 and 5:56, before any run of either program (sha256 `26b3ef9e573b00ecac0f2878ff8860e1dabe84780deadd5681b1528247d3344b` and `a19224dcef7d97df70c9862be4e64b29f2ded8ccd21c919cabdf3d78b0f84a13`). In short:

The number that decides is `Theta`, the integral over `u` from 0 to 1 of `(1 - h(u)/0.11438)_+`. Here `0.11438` is twice the gap of one card.

| `Theta` | what it would mean, by the author's calculation |
| --- | --- |
| below 0.058 | the plan works for degree 3 with the energy bound we can prove |
| 0.058 to 0.060 | it works with one more small lemma, so far only on paper |
| 0.060 to 0.072 | the card spreads fast enough, the energy bound is not yet good enough |
| above 0.072 | the plan does not reach degree 3 with any energy bound we know a way to |

The first three rows need the lower side, `D_R/s` at the lower end of its error. The last row needs the upper side, at the upper end of its error. If the two sides fall into different rows, there is no conclusion. Smaller layers `k = yN` have to pass as well, see `README.md`.

**The author's guess:** `Theta = 0.062`, between `0.058` and `0.067`; `h(0.05) = 0.0475`; `h(0.12)` between `0.10` and `0.115`.

**Checks on the program.** If one fails, the program or the author is wrong, and there is no conclusion: `h(u) >= 0.2310 u`; `h(u) <= 0.2310`, with equality at `u = 1`; `h(u)/u` tends to 1 for `u -> 0` (not proved); `h(u) >= 0.1144` for `u >= 0.31`.

Even a clear result is numerical evidence only. A theorem needs a proof of a lower bound for `h(u)`.

## Run

`python3 two_sides.py test` takes a few seconds and only shows that everything runs.

`python3 two_sides.py full 300` takes up to five hours on four processors: `u` = 0.05, 0.075, 0.1, 0.13, 0.2, 0.3 and, as a test, 1, up to 4000 samples each. All raw lines are kept as files of the run.

## Results

None yet.

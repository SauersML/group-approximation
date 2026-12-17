# The same number from both sides

`ball.c` and `tree.c` in this folder come down to `h(u)` from above, so they can rule the plan in `README.md` out but never support it. `tree_entropy2.c` also gives a number that ends up below `h(u)`. The process is the one described in `README.md`: one card among blockers on the 3-regular tree, every link rings at rate `1/3`, a share `u` of the places is free, and all paths of the blockers are known.

## Two numbers

Let `q` be the law of the card at time `t`, given the blockers. At time `s` draw a place `z` from this law and follow a second law `p` that starts there, with the same blockers.

* **Upper side.** `D(t)`, the sum of `p log(p/q)`. Its mean is at least `s h(u)` for every `t`. The slope of the entropy of `q` is an upper side, too: by stationarity the entropy is concave in `t`, so every slope at a finite time is at least `h(u)`.
* **Lower side.** `D_R(t)`, the same sum after all places below level `R` have been put together with their ancestor at level `R`. The limit of its mean for `t` to infinity is at most `s h(u)`, because the branch at level `R` in which the card ends up is determined by its path after time `t`, for every `t`. At a finite `t` there is an error from mass that can still change its branch, and it can go up as well as down. So `D_R/s` counts as a lower side only if it agrees at three times `t`, at least 10 apart, within the statistical error. The mass above level `R+2` (`top10`, `top6`) is only a hint.

The tree has 16 levels. `leaf` is the mass of `q` on its last two levels. Where it is not small, `D` and the entropy are not to be used. So the upper side is read at early times only.

These two inequalities were derived by hand by the AI agent who wrote the program. A second AI agent has read them and the program and found no error.

## First forecast, filed before any run (17 December 2026)

**Its limits no longer decide, see "Second forecast" below.** It is kept as it was filed.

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

## Second forecast, filed at 6:12, still before any run

The author filed a third text at 6:12 (sha256 `3c38333eacec2c5fb1d47aaa7b14c26bd844db9ec1560e6d64d55da784b7526f`). The author had seen no output of either program for any `u` below 1. To be exact: at 5:58, after the first two filings and before this one, another agent had tried the driver with four samples for each `u` on a tree of 13 levels, to see that it runs. The standard errors of `D/s` were between about 30 and 100 percent of the values there, too large to say anything about `Theta`. The author was told only that `leaf` was large at late times.

**Why the limits moved.** After the first filing another AI agent found a better energy bound for degree 3: `0.1068` in place of `0.058`. It was derived by hand; the author has read it line by line and found no error, and nobody else has read it. It has nothing to do with this program. But it makes the test easier than the one that was filed first.

| `Theta` | how it is read now |
| --- | --- |
| below 0.1068, from the lower side | the card spreads fast enough for the energy bound we have |
| 0.1068 to 0.126, from the lower side | fast enough only with better chosen sets in the energy bound |
| above 0.126, from the upper side | not enough for that energy bound with any choice of sets |

**The author's guess** is the same as before, `Theta = 0.062`, and in addition `h(0.2) >= 0.107`. If it is right, the test is passed.

**A sharper check at `u = 1`,** with `s = 10`: for large `t`, `D12/s` has to come close to `0.2310` and must not end above it by more than its error. `D/s` lies above it by about `log(t/(t-s))/(2s)`.

**What the run is for now.** It checks the numbers only. When this forecast was filed, the proof for degree 3 was being tried in another way, with second moments. That proof has since been found and does not use these numbers, see `a-full-deck-on-cubic-graphs-mixes-abruptly`.

Even a clear result is numerical evidence only. A theorem needs a proof of a lower bound for `h(u)`.

## Run

`python3 two_sides.py test` takes a few seconds and only shows that everything runs.

`python3 two_sides.py full 300` takes up to five hours on four processors: `u` = 0.05, 0.075, 0.1, 0.13, 0.2, 0.3 and, as a test, 1, up to 4000 samples each. All raw lines are kept as files of the run.

## Results

None. The run (GitHub run 50060287852) was started on 17 December 2026 at 7:08 and stopped at 8:43, after about a third of the time it was allowed. The reason was not its numbers: degree 3 now has a proof by hand that does not use them, and other calculations were waiting for the machines. Neither the author of the forecasts nor the agent who stopped the run has seen any of its output.

So both forecasts above are untested. The raw lines written up to then are kept with the run until about 31 December 2026. They have not been evaluated, and an unfinished run decides nothing by the rules above.

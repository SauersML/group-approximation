# Does a full deck mix abruptly on networks with 5 to 64 links per place?

A deck of `N` different cards lies on a large network with `d` links at every place, one card per place. Linked places exchange their cards at
random moments. On networks that are as well connected as possible the whole deck should become random at one sharp moment. For `d = 5` to `64` our
first plan for a proof needed one inequality for each `d` between two explicit functions. The program here was written to check it with bounds that hold in
spite of rounding.

**This run is no longer needed for the theorem, see the page on one visible ring, `one-visible-ring-bounds-how-fast-a-blocked-card-spreads`.** With it
`a-full-deck-mixes-abruptly-on-ramanujan-graphs-proof` proves the theorem for every fixed `d >= 3`. It proves the bounds for the degrees 5 to 64 by hand and
compares the explicit numbers with a program that keeps guaranteed bounds, `experiments/full-deck-one-ring/table.c`. Two AI agents who had no part in
the proof have read both and found them right. So the run described here was dropped on
17 December 2026. With this program no parameters were looked for, except at degree 16 in tests on one computer (seven runs), and the run that counts
was never started. Older programs without guaranteed errors had been tried at other degrees before; the forecast rests on them. For the repair in
`addition-3.md` the total masses of the laws were looked at for all degrees, no margins. The forecast below stays untested. Rules and programs are kept as
they were filed.

**What counts.** By our own rule no degree from 5 to 64 counts as passed before a second program, written by somebody who has not seen this one,
agrees (`addition-2.md`). On 17 December 2026, before the run, it was decided that this second program will not be written. The rule stays as it is.
So whatever the run would have printed, it would have been evidence and not a proof: one program with guaranteed bounds, read by an outsider, not
confirmed by a second one. The proof for these degrees is on the pages named above.

The other degrees never needed such a run. All proofs are by AI agents; no human expert has read them:

* `d = 3`: proof by hand, on main (`a-full-deck-on-cubic-graphs-mixes-abruptly`), read by AI agents who had no part in it.
* `d >= 500`: proof by hand, on main (`a-full-deck-mixes-abruptly-from-degree-five-hundred-on`).
* `d >= 65`: proof by hand, on main (`a-full-deck-mixes-abruptly-from-degree-sixty-five-on`), read by an AI agent who had no part in it.
* `d = 4`: proof by hand, on main (`a-full-deck-on-4-regular-graphs-mixes-abruptly`), read and found right by two AI agents who had no part in it.

## Files

* `what-the-run-has-to-show.md`: the inequality, what a pass proves and what not, and when the run counts as failed. Fixed before the run.
* `addition-1.md`: makes this rule stricter, because of rounding: every printed margin has to be at least `0.00001`. Also fixed before the parameters.
  The program itself only asks for a margin above 0; `check_result.py` applies the stricter rule to its output.
* `addition-2.md`: also stricter, also before the parameters: the energy side has to be calculated by two programs at every degree. `cert_energy.c` and
  `energy.sh` print the bounds of the first program for this comparison. They include `cert_run.c` as it is.
* `addition-3.md`: a repair of `cert_run.c` before the parameter run. A fixed safety constant was far too big for the largest degrees.
* `how-the-bound-works.md`: why the number computed by `cert_window.h` is a lower bound.
  Another AI agent has since read this text and `cert_window.h` line by line and found both right. (The text itself still says "not yet read"; it was
  not touched, because its hash is in the stamp.) The same agent has read `cert_run.c`, found the
  mistake described in `addition-3.md` and found the rest right.
* `cert_window.h`: the card among the blockers. `cert_run.c`: the energy and the comparison. `cert_try.c`: seven known cases.
* The files with `stamp` in the name: time and hash of the rule, of the additions and of the programs, all before the parameter run. For `cert_run.c`
  `programs-stamp-3.txt` holds, not `programs-stamp.txt`.
* `run.sh test | param | run`. The parameters are looked for in floating point and fixed in `parameters.txt`. The run that counts only reads them.

## Forecast, written before the parameters were looked for

* `test`: the seven certified values are 1.238, 1.532, 1.370, 1.217, 1.419, 1.269, 1.302, each below its simulated value. Degree 16 passes with
  the smallest margin 0.0064, at `v = 0`. (This degree was run seven times before the run that counts, to measure the time, after
  repairs of the program and to test `check_result.py`; two of these were before the rule was filed. So it is no blind test. No other degree was run with
  this program. All seven were before the repair in `addition-3.md`.)
* `run`: all 60 degrees pass. The smallest margin of each degree lies between 0.004 and 0.015, and it is at `v = 0` or close to it. The thinnest
  degrees are between 12 and 25. Older programs without certified errors gave margins from 0.0057 (`d = 16`) to 0.0128 (`d = 69`).
* Time: about 5 seconds for the parameters and 2 seconds for the run per degree, on one core. So ten minutes for `param`, five for `run`.

The forecast was written before the repair in `addition-3.md` and is not changed.

If one degree fails, the run has failed, and this will be written here first.

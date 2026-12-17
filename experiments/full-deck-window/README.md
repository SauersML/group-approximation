# Does a full deck mix abruptly on networks with 5 to 64 links per place?

A deck of `N` different cards lies on a large network with `d` links at every place, one card per place. Linked places exchange their cards at
random moments. On networks that are as well connected as possible the whole deck should become random at one sharp moment. For `d = 5` to `64` our
proof needs one inequality for each `d` between two explicit functions. The program here checks it with bounds that hold in spite of rounding.

The other degrees need no such run. All proofs are by AI agents; no human expert has read them. State of 17 December 2026, 8:30:

* `d = 3`: proof by hand, on main (`a-full-deck-on-cubic-graphs-mixes-abruptly`), read by AI agents who had no part in it.
* `d >= 500`: proof by hand, on main (`a-full-deck-mixes-abruptly-from-degree-five-hundred-on`).
* `d = 65` to `499`: proof by hand, written, and read by another AI agent who had no part in it; not yet on main.
* `d = 4`: proof by hand, written, not yet read by anybody who had no part in it, not on main.

## Files

* `what-the-run-has-to-show.md`: the inequality, what a pass proves and what not, and when the run counts as failed. Fixed before the run.
* `how-the-bound-works.md`: why the number computed by `cert_window.h` is a lower bound.
* `cert_window.h`: the card among the blockers. `cert_run.c`: the energy and the comparison. `cert_try.c`: seven known cases.
* `what-the-run-has-to-show-stamp.txt`, `programs-stamp.txt`: time and hash of the rule and of the programs, both before the parameter run.
* `run.sh test | param | run`. The parameters are looked for in floating point and fixed in `parameters.txt`. The run that counts only reads them.

## Forecast, written before the parameters were looked for

* `test`: the seven certified values are 1.238, 1.532, 1.370, 1.217, 1.419, 1.269, 1.302, each below its simulated value. Degree 16 passes with
  the smallest margin 0.0064, at `v = 0`. (This degree was run six times before, to measure the time and after
  repairs of the program, two of them before the rule was filed. So it is no blind test. No other degree was run with this program.)
* `run`: all 60 degrees pass. The smallest margin of each degree lies between 0.004 and 0.015, and it is at `v = 0` or close to it. The thinnest
  degrees are between 12 and 25. Older programs without certified errors gave margins from 0.0057 (`d = 16`) to 0.0128 (`d = 69`).
* Time: about 5 seconds for the parameters and 2 seconds for the run per degree, on one core. So ten minutes for `param`, five for `run`.

If one degree fails, the run has failed, and this will be written here first.

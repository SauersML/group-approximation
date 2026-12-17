# One level of a law that keeps one bit on a line in spite of noise

A one-dimensional cellular automaton with a prepared start can keep one bit although every place fails at random. This is Theorem 1 of P. Gács, *Reliable computation with cellular automata* (1986), and the scheme (blocks that simulate bigger cells, cells that die, holes that heal, blocks that grow into a dead neighbour) is his. A draft arranges the proof in a few pages. Several earlier versions of the draft were false in small rules. This program looks for exactly that kind of mistake. **It proves nothing.**

- `one-level.cpp`: the law of a cell, written out: the rules (D), (F), (P), (R), (L), the time table of 39 stages, seven copies, the growing sweeps of an extension. An adversary places islands of failures (killed cells, false words, false signals, false timers, foreign cells), decides every fight between overlapping cells, and uses every freedom that the axioms leave where bodies are disputed.
- `run.sh`: compiles and runs several modes side by side.

**Checked:** the axioms A0 to A3 for the big cells, and that an undisputed big cell loses at most 3 passes in a stage.

**Forecasts, written before the first run.** `random`, `search`, `foreign`: no violation. `validate`: the short way and the long way always agree. `gap`: with the starting value R a hole of g cells closes exactly if g <= 2R and no provisional cell is farther than R from the permanent ones; with the starting value 0 wider holes close and runs get about twice as long.

**Modes.** `random`: islands, all inequalities of the proof hold in scaled form (they are checked at the start). `search`: the same, but islands are moved step by step to where an undisturbed big cell loses most passes. `foreign`: a foreign block on top of a row, or junk at the start, without islands and with shorter passes. `validate`: undisturbed passes are computed at once in the other modes; here the short way and the long way are compared. `gap`: one block with one hole. A newborn cell must show some distance to the permanent cells; the law says R. The value 0 is a mistake that a reader found, and it is run on purpose, to see whether this test can see such a mistake.

**First run (17 December 2026, small).** `random` (23 runs, 128 islands, 2043 big steps) and `search` (41 runs, 236 islands, 3711 big steps): no violation, as forecast; an undisturbed big cell never lost more than one pass. `validate`: always the same. Two forecasts failed, both because of the test and not because of the law:
- `gap` did not see the mistake 0: the longest run was 25 instead of 24. In the small constants R = 24 is hardly more than the 20 steps between two orders, and in this time the wrong value 0 has nearly been repaired. In the draft R = 1000. So `gap` now runs with s = 40, R = 135. New forecast: with R no change; with 0 runs of about 2R = 270.
- `foreign` reported 8 deaths against the law in 4 runs. All of them are blocks on which the foreign block had been put by hand in the same period. If both sides lose cells in this act, nobody survives, and no axiom speaks about it. Such periods are now counted, but not judged. New forecast: no violation.

**How the first run counts.** As failed in its two side checks, `gap` and `foreign`, also if a later run is clean. Both runs are reported here.

**What counts as passed in the second run** (written down while it was running, before any of its output was read; seed 7, commit b55cf597bec). All of the following:
1. `validate`: the two ways of computing agree in every run.
2. `random` and `search`: no violation, with at least 1000 big steps judged in each.
3. `foreign`: no violation, with at least 100 big steps judged. The number of periods that were counted but not judged is reported; if it is larger than the number of judged ones, the mode counts as not tested.
4. `gap` with the value R = 135: every hole of at most 2R cells closes, no wider one closes, and no run of provisional cells is longer than R.
5. `gap` with the wrong value 0: some run is longer than 200 cells (forecast: about 270). If this is not seen, the test is blind for the very mistake that it should see, and the whole run counts as failed, whatever the other modes say.

If one of these fails, the page about the law keeps the sentence that the test has not been passed, and the reason is written here. A run that passes says only that the test found no mistake in small constants.

**Second run (17 December 2026, GitHub run 50071593578, seed 7). Passed by the rule above, which was filed while the run was in progress. The program itself said no.**
- `validate`: 3 runs, always the same. `random`: 17 runs, 98 islands, 1510 big steps. `search`: 45 runs, 270 islands, 4083 big steps. `foreign`: 6 runs, 250 big steps judged, 9 not judged. No violation in any of them.
- `gap` with R = 135: 315 holes, all as forecast; longest run 135; widest closed hole 270.
- `gap` with the mistake 0: longest run 315. So cells stand much farther from the permanent ones than the law allows, and the test sees the mistake. But no hole wider than 2R was closed at the end, although this had been forecast before the first run. The program asked for both, printed "the test is blind" and ended with an error; the rule above asks only for the long run. Both verdicts are left as they are: the test sees that the mistake breaks the bound R, and it has not shown that the mistake changes the final state of a hole.

**For the third run** the program judges `gap` by the rule above, and it also reports the widest hole that was full of cells at some time. Forecast, written before that run: with R never more than 2R = 270; with 0 some hole wider than 270 is full for a time. The rule for passing is the same as for the second run; the new forecast is reported, but does not count.

**Third run (17 December 2026, GitHub run 50077281677, seed 100). Passed by the rule above, and the program says so, too.**
- `validate`: 4 runs, always the same. `random`: 15 runs, 85 islands, 1316 big steps. `search`: 40 runs, 240 islands, 3622 big steps. `foreign`: 15 runs, 595 big steps judged, 22 not judged. No violation in any of them.
- `gap` with R = 135: 315 holes, all as forecast; longest run 135; no hole wider than 270 was full of cells at any time.
- `gap` with the mistake 0: longest run 315, and a hole of 472 cells was full for a time. So the new forecast held: with the mistake a block that has lost too much can look whole for a while. At the end no hole wider than 270 was closed, as in the second run.

**Not tested:** the machine inside a pass (one sweep collects, one sweep writes), the recursion theorem, different phases of the small cells, two cells of different classes on exactly the same body, islands together with a foreign block. The constants are much smaller than in the draft. The law of the big cells is a test law that mixes everything it reads, so that a false reading shows up. One small deviation: a repair order is not given at all if the new cell would be farther than R from the permanent cells.

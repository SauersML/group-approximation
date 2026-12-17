# One level of a law that keeps one bit on a line in spite of noise

A one-dimensional cellular automaton with a prepared start can keep one bit although every place fails at random. This is Theorem 1 of P. Gács, *Reliable computation with cellular automata* (1986), and the scheme (blocks that simulate bigger cells, cells that die, holes that heal, blocks that grow into a dead neighbour) is his. A draft arranges the proof in a few pages. Several earlier versions of the draft were false in small rules. This program looks for exactly that kind of mistake. **It proves nothing.**

- `one-level.cpp`: the law of a cell, written out: the rules (D), (F), (P), (R), (L), the time table of 39 stages, seven copies, the growing sweeps of an extension. An adversary places islands of failures (killed cells, false words, false signals, false timers, foreign cells), decides every fight between overlapping cells, and uses every freedom that the axioms leave where bodies are disputed.
- `run.sh`: compiles and runs several modes side by side.

**Checked:** the axioms A0 to A3 for the big cells, and that an undisputed big cell loses at most 3 passes in a stage.

**Forecasts, written before the first run.** `random`, `search`, `foreign`: no violation. `validate`: the short way and the long way always agree. `gap`: with the starting value R a hole of g cells closes exactly if g <= 2R and no provisional cell is farther than R from the permanent ones; with the starting value 0 wider holes close and runs get about twice as long.

**Modes.** `random`: islands, all inequalities of the proof hold in scaled form (they are checked at the start). `search`: the same, but islands are moved step by step to where an undisturbed big cell loses most passes. `foreign`: a foreign block on top of a row, or junk at the start, without islands and with shorter passes. `validate`: undisturbed passes are computed at once in the other modes; here the short way and the long way are compared. `gap`: one block with one hole. A newborn cell must show some distance to the permanent cells; the law says R. The value 0 is a mistake that a reader found, and it is run on purpose, to see whether this test can see such a mistake.

**Not tested:** the machine inside a pass (one sweep collects, one sweep writes), the recursion theorem, different phases of the small cells, two cells of different classes on exactly the same body, islands together with a foreign block. The constants are much smaller than in the draft. The law of the big cells is a test law that mixes everything it reads, so that a false reading shows up. One small deviation: a repair order is not given at all if the new cell would be farther than R from the permanent cells.

# One level of a law that keeps one bit on a line in spite of noise

The law belongs to a draft proof that a one-dimensional cellular automaton with a prepared start keeps one bit although every place fails at random. The result is contained in a theorem of P. Gács (1986, 2001); the draft looks for a shorter proof. Several earlier versions of the draft were false in small rules. This program looks for exactly that kind of mistake. **It proves nothing.**

- `one-level.cpp`: the law of a cell, written out: the rules (D), (F), (P), (R), (L), the time table of 39 stages, seven copies, the growing sweeps of an extension. An adversary places islands of failures (killed cells, false words, false signals, false timers, foreign cells), decides every fight between overlapping cells, and uses every freedom that the axioms leave where bodies are disputed.
- `run.sh`: compiles and runs several modes side by side.

**Checked:** the axioms A0 to A3 for the big cells, and that an undisputed big cell loses at most 3 passes in a stage.

**Forecast, written before the first run: no violation.**

**Modes.** `random`: islands, all inequalities of the proof hold in scaled form (they are checked at the start). `search`: the same, but islands are moved step by step to where an undisturbed big cell loses most passes. `foreign`: a foreign block on top of a row, or junk at the start, without islands and with shorter passes. `validate`: undisturbed passes are computed at once in the other modes; here the short way and the long way are compared.

**Not tested:** the machine inside a pass (one sweep collects, one sweep writes), the recursion theorem, different phases of the small cells, two cells of different classes on exactly the same body, islands together with a foreign block. The constants are much smaller than in the draft. The law of the big cells is a test law that mixes everything it reads, so that a false reading shows up.

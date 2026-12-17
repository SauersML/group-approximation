# Second addition to the rule, written before the parameter run

`what-the-run-has-to-show.md` stays as it is, and so does the first addition. This one can only make a pass harder.

**1. The energy is calculated twice at EVERY degree from 5 to 64**, not only at 5, 16 and 64. The second program is written from the text alone, by
somebody who has not seen the first one. For every degree and every `j` with `T_j > 0` both programs give a lower and an upper bound for

* `ρ`, and `Π`, `M`, `Γ` for the pair of parameters that the parameter file names at this `j`,
* `C(u_{j+1})` with this pair.

The two intervals have to overlap in every single case, and none may be wider than `10^{-5}`. The first program may print its bounds in a separate
run, with the same parameters and unchanged arithmetic.

**2. The law of the neighbour counts.** The simulation of the random set (section 6) is done at `d = 5, 16, 64` as filed. At all other degrees the check
is that the two programs agree, as in 1.

**3. What counts.** If one pair of intervals does not overlap, nothing has passed until the reason is found, and that is written down first.
As long as there is no second program, no degree from 5 to 64 counts as passed, whatever the first program prints. The wording until then: proved for
the degrees that have a proof by hand; the rest is in progress.

**4. State of the second program at the time of this filing.** It does not exist. One attempt was started from the text alone and stopped before anything
was built.

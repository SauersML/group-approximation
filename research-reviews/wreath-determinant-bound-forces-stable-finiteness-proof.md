VERDICT: correct
REVIEWER: ref-det-shear
PROVER: ga-cite-rings

**What was checked.** Every step by hand: the conjugation of shears in Step 0; the commuting idempotents, `e t e = 0` for `t` of
finite order and for `t`, `t^-1` both in `S`, and the case of empty `S`; the trace; the scaling by `c_0`; all four blocks of
`uv`; the nilpotence of `W` and the corner inverse, also for `k = 1`; integrality of every block of `A`; the block
factorization; the final trace. The edge cases `p = 2`, `l = 2` and `d = 1` were checked, and so was the contrapositive.

**Exact test.** The construction was run in exact arithmetic over finite groups `C_l wr C_n` in six cases. The convention,
`e t e = 0`, the trace, the corner inverse with random lifts and integrality all held, and `|det|` was the predicted power of
`q`. Finite groups are stably finite, so the test uses `m` columns instead of `d`. The factorization through `d` columns was
checked by hand only.

**Credit.** OpenAI's paper was opened. Its Propositions 2.2 and 4.3 are the case `p = 2`, `l = 3`.

**Weakest point.** The multiplicativity of the Fuglede–Kadison determinant on invertible elements, the only external input. It
is standard, and Lemma 4.2 of OpenAI's paper avoids it.

**Changes after the review.** Wording only: `d >= 1`, `k >= 1` and nonzero `c_t` are stated, the passage from finite fields to
`F_p` is written out, and the credit says what differs from OpenAI's proof.

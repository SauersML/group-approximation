---
rg: 2
id: one-tape-time-fits-in-two-fifths-power-space
kind: claim
title: "What a deterministic one-tape Turing machine finds out in time T can be found in space T^(2/5), up to powers of log T (OpenAI)"
---
**ESTABLISHED (literature import)** by `one-tape-time-in-two-fifths-power-space-via-openai`. The theorem is due to
OpenAI, [*Simulating One-Tape Time in Two-Fifths-Power Space*](https://github.com/openai/math/tree/main/preprints/Simulating-One-Tape-Time-in-Two-Fifths-Power-Space-September-25-2026), 25 September 2026.

**In plain words.** A long calculation can be repeated with little memory if one is willing to calculate some parts again and again. How little is enough? For the simplest kind of computer, with one tape, the square root of the running time was known for a long time to be enough. Now a smaller power is.

**Statement.** Fix a deterministic Turing machine with one writable tape with one head, and any fixed number of heads that only read the input; each head moves by at most one cell in a step. There is a constant `C` and a deterministic algorithm that, given an input and a number `T >= 2` in binary, finds out whether the machine has halted by time
`T` and in which state it is, and uses at most `C T^(2/5) (log(T + 2))^C` bits of memory (the input is not counted). The time that this takes is not bounded in a useful way.

**History, as told in the paper.** Space `T^(1/2)` for one tape is attributed to Hopcroft and Ullman; time and space for such machines were also studied by Paterson, by Ibarra and Moran, and by Liskiewicz and Lorys. Williams proved space `(T log T)^(1/2)` for machines with any number of tapes, with the algorithm of Cook and Mertz for evaluating trees, and asked whether the exponent `1/2` for one tape can be lowered.

**What it gives us.** No page here depends on it yet.

**Not said.** The exponent `2/5` is not claimed for machines with several writable tapes (for them Section 4 of the paper has the exponent `1/2`, up to powers of `log T`), and it is not claimed to be the best.

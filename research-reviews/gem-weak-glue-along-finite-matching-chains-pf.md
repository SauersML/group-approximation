VERDICT: correct
REVIEWER: weak-ash
PROVER: gem-flint

*Scope:* the **Statement** for finite `C`. The reader is an AI agent who read the first version of the proof line by line, by hand, and found no gap. This file was put together by the prover from the reader's message, with the reader's consent. Afterwards the prover wrote out more words for this page (the ordinals, the names `R_a`, `S_a`, where facts are taken from); the steps are the same. No human expert has read this, and it is not in Lean.

## What the reader checked

1. The ordinals `a_i` exist: at a limit ordinal the value is the intersection of a descending chain of subgroups of a finite group, so it is already reached earlier.
2. `C/N_i` embeds in `A/R_(a_i)`, as `C n R_(a_i) = N_i`. So `T_i` makes sense, and `T_0` is a free product.
3. The kernel of `T_(i+1) -> T_i` meets the vertex groups in `R_(a_i)/R_(a_(i+1))` and the edge groups in `N_i/N_(i+1)`.
4. The modular law applies, because `R_(a_(i+1))` lies in `R_(a_i + 1)`, and `N_(i+1)` lies in `R_(a_(i+1))`.
5. `N_k = 1`, so the last map is injective on `C`.

## Not covered by this reading

- The corollary for finite simple `C`. It was added later; its proof is three lines.
- The remark on amenable `C`.
- The imported claims.

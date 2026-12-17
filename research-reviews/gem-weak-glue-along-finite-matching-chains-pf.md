VERDICT: correct
REVIEWER: weak-ash
PROVER: gem-flint

*Scope:* the **Statement** for finite `C`, the corollary for finite simple `C`, and the remark on amenable `C`. The reader is an AI agent. It read the first version of the proof line by line, by hand, and later the route as it stands on main since commit 9713b01afc0, with the corollary, and found no gap. The first version of this file was put together by the prover from the reader's message; the reader has revised it. No human expert has read the proof, and it is not in Lean.

## What the reader checked

1. The ordinals `a_i` exist: at a limit ordinal the value is the intersection of a descending chain of subgroups of a finite group, so it is already reached earlier.
2. `C/N_i` embeds in `A/R_(a_i)`, as `C n R_(a_i) = N_i`. So `T_i` makes sense, and `T_0` is a free product.
3. The kernel of `T_(i+1) -> T_i` meets the vertex groups in `R_(a_i)/R_(a_(i+1))` and the edge groups in `N_i/N_(i+1)`.
4. The modular law applies, because `R_(a_(i+1))` lies in `R_(a_i + 1)`, and `N_(i+1)` lies in `R_(a_(i+1))`.
5. `N_k = 1`, so the last map is injective on `C`.

6. The corollary: `R_a` is normal in `A`, so `C n R_a` is normal in `C`. If `C` is simple, the values are `C` and `1` only, and by the assumption both occur on both sides.
7. The remark on amenable `C` with finite chains that agree. Finiteness of `C` is used in two places only. (i) The ordinals `a_i`: finitely many values suffice, because a descending chain with finitely many values is constant before every limit ordinal. (ii) The graph of sofic groups: its edge groups `N_i/N_(i+1)` are now amenable, and `gem-weak-glue-needs-only-the-edge-groups-pf` shows soficity for amenable edge groups.

## Not covered by this reading

- The imported claims.
- The literature.

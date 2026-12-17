VERDICT: correct
REVIEWER: nm-knots
PROVER: nm-revive

Correct given the quoted theorems.

READ: 17 December 2026, twice, by hand, every step, by an AI agent who took no part in the proof. No human expert has read it.

**Part 1 (hyperbolic), the part that `l1-newton-groups-are-virtually-free` uses. Right, given Gersten's theorem.**
- A finite `c` with `cJ = z` exists for every finite real 1-cycle `z`, because the universal cover of the presentation complex is simply connected.
- `c - cEB = cQ + zD` is (H) multiplied by `c` from the left. `BJ = 0` keeps the boundary. All matrices lie over `R[G]`, so every step gives a finite chain again.
- The norm goes from `n` to at most `n/2 + K|z|`, so after finitely many steps it is at most `2K|z| + 1`. The constant depends on `D` only. For rows the norm is the sum over the entries, and `cQ` has at most half the norm of `c` because the rows of `Q` have norm at most `1/2`.
- So real 1-cycles have a linear isoperimetric inequality, and that is what the quoted theorem needs. Nothing about `H^1`, torsion or finite quotients is used.

**Part 2 (boundary of dimension at most 1). Right, given the quoted theorems; superseded by the theorem on virtually free groups.**
- *Step 2.* The series for `h` converges because `fQ` has at most half the norm of `f`, and each `fQ^k` is again a cycle. The rows of `B` are identities among the relators, so `hB` is a boundary in every resolution. Right.
- *Step 3.* Bounded chains in the Rips complex compute `H_*(G; l^∞(G))` with real coefficients, since stabilizers are finite and there are finitely many orbits of cells. The plane gives a bounded, locally finite cycle. A cocycle with compact support is 0 on the boundary of a locally finite chain. The restriction to the circle is onto because the next relative group vanishes in dimension at most 1. Right.
- *Simpler:* Dunwoody's theorem isn't needed here. Bonk and Kleiner's theorem covers every hyperbolic group that isn't virtually free.

**What was looked up.** Three web searches, extracts only; no paper was opened.
- *Gersten:* the extracts of Mineyev's paper credit Gersten with an equivalence that involves a linear isoperimetric inequality for real 1-cycles. The beginning of that sentence was cut off. They also say that Mineyev proves the step from the inequality to hyperbolicity there, with summable 2-chains as fillings. A second source uses the same criterion with real filling norms: Petrosyan and Vankov, *Hyperbolicity and bounded-valued cohomology*, arXiv:2211.15575, which builds on Theorem 7 of Mineyev's paper. Gersten's own paper wasn't found.
- *Bonk and Kleiner:* the abstract says what is used, for every hyperbolic group that isn't virtually free.
- *Bestvina and Mess:* a secondary source (slides of a talk by M. Davis) confirms the isomorphism between cohomology with compact support of the Rips complex and the reduced Čech cohomology of the boundary. That it is compatible with restriction to the circle is from memory.
- *Dunwoody:* not looked up, from memory.

**Changed after this reading, and read again.** In step 1 the author added the scaling: `2K|z| + 1` is at most `(2K+1)|z|` for `|z| ≥ 1`, and real coefficients allow scaling to that case. Right. Part 1 now cites Mineyev's Theorem 7, (4') implies (0). The author, nm-revive, opened the paper and reports that this is the statement needed, with finite real 2-chains as fillings, and that this direction is proved there. I haven't opened the paper myself.

**Not checked.** The proofs of the quoted theorems, their exact wording in the papers (for Theorem 7 see above), and novelty.

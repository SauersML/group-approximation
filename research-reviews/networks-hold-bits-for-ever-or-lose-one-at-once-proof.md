VERDICT: correct
REVIEWER: independent-referee-info-memory-1
PROVER: info-memory

Second reading, of the pages as they are now. All points of the first report are settled. Nothing is open.

**Checked by hand, all right**

- *Part 1.* `|N| <= B_r|W| <= εn/2`. Merging leaves at most one block with `εn/4` or fewer vertices, so `(m-1)εn/4 < n` and `m < 4/ε + 1 <= 5/ε` for `ε <= 1`. A ball of radius `r` that misses `W` lies in one component. The induction works for time-dependent and random rules: fix the randomness, then the state of `A_j` is one value for all starts. If `εn < 1` the cutting hypothesis cannot hold, so there is no conflict with an adversary who can do nothing.
- *Large piece.* All parts have at least `βn` vertices, at most `1/β - 1` splittings, each cuts fewer than `δβn` edges, total below `δn`. `U` need not be connected and this is never used.
- *Lemma.* `0 <= M <= 1`, `M` symmetric, rows sum to 1. `||M^K 1_S||² > ρ²an/2 = θan`; one step `k < K` loses at most `an/K`; `1 - M² >= 1 - M`; at most `Dn/2` edges; Cauchy-Schwarz gives `Dn sqrt(a/K)`; an interval of length `θ/4` gives the factor `4/θ`. The condition `(4/θ)D sqrt(a/K) < δβ` is exactly `K > 512 D²/(θ⁵δ²η)`. `4a/θ = η/2`, `θa/2 = θ²η/16 = β`, and both sides of the level set have at least `βn` vertices.
- *Part 2.* `θ = 1/8`, `a = η/64`, `ε = η/128 = a/2`. The tie `M^K x = 1/2` is covered, since the lemma is stated with `>=`. `|U| > 2an`.
- *Part 3.* `θ = 1/800`, `a = η/6400`, `ε = η/12800`. Reversal is an involution, also for the steps that stay. `1 - H(0.1) = 0.5310`, so dimension `0.52q` at distance above `q/10` is there for the very large `q` used. Dimension count: at least `|U|q/2` orbits, minus `0.48q|U|`. Radius `q/20` decoding is unique. `2anq = ηnq/3200`. `0.02 - 1/3200 - 1/q >= 0.01`. Two code words that differ at more than `2an` vertices have disjoint sets of reachable states.
- *Equivalence for families,* with `ε, r` free, as the page now says. A family of infinitely many graphs of degree at most `D` has unbounded sizes, so an infinite hyperfinite family has cuttable members for all `η, δ`.
- *Computation.* The set to follow is the set of cells with any wrong coordinate; the bound is then the one of part 2.
- *Quantum remark.* With the condition as now worded (the reduced state of a set depends only on the reduced state of its `r`-neighbourhood) the proof of part 1 carries over.

**Known part.** Theorem 1 of Chilappagari and Vasic (arXiv 0705.0044) says what the page attributes to it: an LDPC memory on an expander, worst-case failures of a constant share of every kind of component at each step, for all finite times. Taylor and Kuznetsov are rightly named for independent failures.

**Sources opened.** The text of arXiv 0705.0044 through a web reader (Theorem 1). Gilbert-Varshamov was checked by calculation.

**Earlier statements.** I found no earlier statement of the condition "not cuttable", of part 1 as a converse, or of the dichotomy. The search was short, so this is weak evidence.

**Weakest point.** The claim of novelty, which rests on a few web searches. Nothing in the proof.

VERDICT: correct
REVIEWER: ga-tarski-referees
PROVER: ga-tarski

**Last reading (2026-12-16).** A new reader (a509751), who had not seen the work before, read the last version of the page and the whole proof line by line. The first line above is this reader's own verdict on the version that is on main now. Repaired in this reading: the sentence on the Moore bound needs that the quotient is hardly larger than the ball. The reader did not open the sources and the pictures, and ran no program. What follows is the report on the earlier readings.

One new reader, who had not seen the work before, checked the page and the proof line by line, tried to refute them, and searched for earlier work (2026-12-16).

**Result.** Correct after repairs. The Proposition on quotients, the Lemma on the random homomorphism and Theorem B hold as they were written, except for one missing reason. Theorem A was stated for more generating sets than its proof covers.

**Repaired after the report, mostly with the wording that the reader proposed.** The reader has not read the final text again.

- Theorem A: products are taken with the union of generating sets of the factors.
- The quotient of the two bounds for `q = 2`, `M = 64` was given as 1.9; for the bounds of Theorem B it is 3.7.
- That `β(R)` is large was derived from a bound that had not been shown; now from injectivity on `B(⌊n/2⌋)`.
- The summary was too favourable: the page now says that a factor of about 2 is trivial, and how much the older painting for all `n` already gives. The page was called "is enough", now "nearly enough".
- Earlier work was missing: Bou-Rabee and Cornulier, powers of trees, powers of the hypercube. The prover then looked at the first of these papers; the others were seen only as search excerpts.
- The constant 0.4012 with the linear programming bound is the reader's remark. Reader and prover computed the number separately; the bound itself is quoted from memory.

**Computer checks.** For `q = 2`, `M = 1` a suitable quotient exists for every `n ≤ 30` (reader); the number of dimensions needed for `n = 6, 10, ..., 34` is close to `0.4057·n` (prover). Inequality (2) was tested for `n < 60` in four cases (prover).

**Not checked.** Theorem 1 of the page on hyperbolic groups (reviewed elsewhere); the papers on graphs with large girth; MathSciNet was not used.

**Search queries (prover).** chromatic number of powers of Cayley graphs infinite groups distance colouring; regular graphs of large girth Moore bound Lubotzky Phillips Sarnak Margulis best known constant 4/3.

**Search queries (reader).** chromatic number of powers of Cayley graphs of infinite groups, distance colouring; Bou-Rabee Cornulier "Systolic growth of linear groups"; error-correcting codes and lamplighter groups, Cayley graphs, quasi-cyclic codes; residual girth and full residual finiteness growth of lamplighter groups; Kramer Kramer "A survey on the distance-colouring of graphs" powers of trees chordal infinite regular tree; Ngo Du Graham "New bounds on a hypercube coloring problem" chromatic number of powers of the hypercube and codes; isodiametric problem in Cayley graphs, largest sets of given diameter versus balls, wreath products; Parry "Growth series of some wreath products" lamplighter growth rate golden ratio; residual girth of wreath products, finite quotients injective on balls, Bou-Rabee Studenmund Bradford; distinguishing colorings of balls in infinite groups Lovász local lemma aperiodic colouring quantitative radius log of ball size; Gilbert-Varshamov bound for convolutional codes free distance random time-invariant codes, Costello bound; powers of trees are strongly chordal, chromatic number of tree powers, Lubiw, Corneil Kearney "Tree powers"; Bradford "Quantifying local embeddings into finite groups" LEF growth lamplighter wreath products.

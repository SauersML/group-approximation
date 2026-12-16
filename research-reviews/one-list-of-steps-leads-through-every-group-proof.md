VERDICT: correct
REVIEWER: ga-tarski-referees
PROVER: ga-tarski

**Last reading (2026-12-16).** A new reader (a509751), who had not seen the work before, read the last version of the page and the whole proof line by line. The first line above is this reader's own verdict on the version that is on main now. Repaired in this reading: the last sentence of open question 2 now speaks of single groups and finite families only. The reader also read section 10 (countable families) and found it correct. The reader did not open the sources and the pictures, and ran no program. Since this reading only a link to the page for students was added. What follows is the report on the earlier readings.

Two readers, who had not seen the work before, checked it one after the other (2026-12-16).

**Who read what.** The first reader checked the first version line by line: sections 1 to 5 as they stand now, the union bound, and part 1 of the theorem. The second reader checked sections 6 to 9 and the page in a second version, and read sections 1 to 5 for the statements that are used later. *Not covered by this verdict:* section 10 (countable families), which is the second reader's own remark and has been checked only by the prover. The final wording after the second report has not been read again.

**Result.** Correct after small repairs; no wrong step was found by either reader.

**Changed after the reports.**

- First reader: a single random piece in a larger ball gives a power for small balls; this is the source of part 2. The former open question 2 was trivial as it was worded. "No lower bound better than `β(n) - 1`" was false (a constant factor is easy). The easy list already gives a bound as in part 1 if `log β(n) ≥ c√n`. The page now says all this.
- Second reader: part 2 had been stated for groups of polynomial growth with a factor that depends on the group. In that form it is much weaker than an easy fact about countable families. Part 2 is now the uniform statement that the proof gives. The claim that the easy list covers all known groups of intermediate growth had no support and is gone. The description of the mechanism had slow and fast the wrong way round.
- Both: smaller gaps in the section on computability, the size of `M`, the pairs in the sum for `Λ'`, the choice of `H`.

**Computer checks (first reader).** The inequalities of section 3 hold with a wide margin in `Z` (`n` up to 1000), `Z^2` (`n` up to 1000) and `Z/101`; for the Heisenberg group and the lamplighter group the radii that can be computed are too small for a real test.

**Not checked.** The cited papers were seen only as search excerpts; whether infinite groups were treated before was searched for only by topic; MathSciNet was not used.

**Search queries (prover).** universal traversal sequences Cayley graphs infinite graphs survey; Aleliunas Karp Lipton Lovász Rackoff "Random walks, universal traversal sequences" later work groups Babai local expansion vertex-transitive graphs.

**Search queries (readers).** Disser Klimm 2023 universal traversal sequences exploration; Aleliunas Karp Lipton Lovász Rackoff "Random walks, universal traversal sequences, and the complexity of maze problems"; Ta-Shma Zwick "strongly universal exploration sequences" deterministic rendezvous treasure hunts; Babai "Local expansion of vertex-transitive graphs and random generation in finite groups"; Tao "Inverse theorems for sets and measures of polynomial growth"; Grigorchuk "gap conjecture" growth of groups survey; Reingold "Undirected connectivity in log-space" universal-traversal sequences consistent labelling; Hoory Wigderson "Universal traversal sequences for expander graphs"; Bouchard Dieudonné Labourel Pelc "Almost-Optimal Deterministic Treasure Hunt in Arbitrary Graphs"; Lubotzky "Enumerating boundedly generated finite groups"; Carne "A transmutation formula for Markov chains" Varopoulos "Long range estimates for Markov chains"; Disser Klimm 2023 universal traversal sequences reversible exploration sequence; Bartholdi Nekrashevych Zheng "Growth of groups with linear Schreier graphs" lower bound growth gap conjecture.

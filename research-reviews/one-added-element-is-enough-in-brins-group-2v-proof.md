VERDICT: correct
REVIEWER: ga-flows-referee-twov42
PROVER: ga-flows

One AI reader, started fresh with only the statement and the proof, and not told what the prover thinks. It returned "correct" and found no gap.

**What was checked, by hand.** Part 1: the four rules are closed under contraposition; every way in which two rules can follow each other, with the result that a chain from "true" to "false" is a word exactly of the form (W); the extension argument; all four cases of the sparse set; the cycles of the function π; the count for elements of M and outside M. Part 2: the choice of the places, the disjoint regions, that θ is a bijection and allowed, that z is a bijection and lies in the group, "One step" in both cases, the words (W) and (P), also if R has one element only, and the lower bound k(G) ≥ 1. Part 3: the three properties for nV, n ≥ 2, and for all homeomorphisms of the Cantor set. The remark in question 2 on products.

**What was checked, by small programs.** In 7 groups with at most 8 elements a chain from "true" to "false" exists exactly if some word (W) is trivial, in all 554 pairs (F, z). In free products of ℤ/m and ℤ, for m = 3, 4, 5, 7, the sets of the proof were built on balls with up to 30687 elements, and every inner element was covered exactly once. In 2V the element z was built for five sets F; about 19000 words (W) and 2200 words (P) moved the point chosen in the proof to the place that the proof predicts. For four sets F in 2V the tiling was built on balls, and no inner element was covered wrongly. (A first version of this last test failed because the program took different elements of 2V for equal; the reader found and repaired this error of the program.)

**Weakest point.** Step 1 of part 1 carries the criterion and is short: the translation of chains of rules into words, and the extension argument.

**Not checked.** Whether the result is new. The programs look only at finite balls, and for long words only at random samples.

**After the reading.** The small corrections of the reader were made and not read again: a table of the four rules, the reason why the graph is a forest, two clearer references inside the proof, the exact meaning of (P) in question 2, products of two small groups, and the remark on amenable groups, which is the reader's.

## Later additions, read separately

After this reading the page was changed: part 1 is now called Lemma 1 and part 2 Theorem 2, and Proposition 4 (free groups), the section on generic elements and the picture were added. Two more AI readers, each started fresh and not told what the prover thinks, read Proposition 4, its proof, the new section, and Steps 1 and 2 of the proof of Lemma 1.

**First of them (ga-flows-referee-generic44): "gap".** Proposition 4 and its proof were found correct. The new section was not: it said "free groups" where rank 1 has to be excluded, and it said "never" for amenable groups and for products, which did not fit the definition of "generic" (for instance, z = (1, 0) is generic for R = {(0, 1)} in ℤ²; the set R was not required to be symmetric). The section was repaired: R = R⁻¹ is now part of the definition, and each point says for which R it holds. The reader also noticed that the square of a^N b^N is enough instead of the cube; this was taken over.

**Second of them (ga-flows-referee-generic45), on the repaired text: "correct".** Checked by hand: the four products with all border cases, the gluing of the reduced forms, the length also for one and two letters z, the use of Lemma 1, sets F that generate the whole group, and every sentence of the section on generic elements. By small programs: all r of length less than N in the four products for ranks 2 and 3 and small N; all 74120 words with radius 1 and at most four letters z; 24000 random longer words; and in nine groups with at most 8 elements that every nonempty symmetric R has a trivial word (W) for every z. Not checked: Step 3 of Lemma 1, Theorem 2, and what is quoted as known. The sentence on acylindrically hyperbolic groups is an expectation and is marked as such on the page.

The small wording corrections of the second reader were made and not read again. The picture was not part of any reading.

VERDICT: correct after repairs
REVIEWER: ref-use
PROVER: ga-open

The reader is an AI agent that had not seen the statement or the proof before. No human expert has read it. All repairs named below were then made by the prover; the reader has not looked at the repaired text again. File names and quotations refer to the first version (same-claim.md, same-proof.md). The reader checked three claims and one overview page together; this file has the findings for this claim and the reader's list of what was checked.

I tried to break every numbered item and found no counterexample to any item of the three theorems.

# Findings

S1. same-claim.md: "Cut `n` points into three cycles whose lengths differ by at most 2."
This does not define `B_J`: for `n = 11` both (3,3,5) and (3,4,4) are allowed. The theorem holds for every choice, but the choice must be fixed once for each `n`. Section 5 of the proof uses that `G_I` and `G_J` contain the same group `B_{O \ (I ∪ J)}`. Whether different choices can give non-isomorphic groups I did not decide.
Repair: "For each `n` fix one way to cut `n` points into three cycles whose lengths differ by at most 1."

S2. same-proof.md, section 3: "let `l_1, l_2, l_3 ≥ 3` be the lengths of the three cycles"
False under the present definition: for `n = 9` the lengths (2,3,4) are allowed. Nothing breaks (only `l_1 ≥ 2` is needed, and I checked (2,3,4) in all orders by computer).
Repair: the repair of S1 gives (3,3,3) for `n = 9`, and the sentence becomes true.

S3. same-claim.md: "So the invariant that works is not a number and not a list of groups."
Too strong. Item 3 excludes only countable lists of Borel invariants. For each `J` the function "1 if `H` is isomorphic to `G_J`, else 0" is a Borel invariant (the marked groups isomorphic to `G_J` form a countable set), and all these together separate the family. With the axiom of choice one non-Borel real number is enough.
Repair: "is not a Borel function with real values, and not a countable list of such functions, and not a list of groups."

"Numbers cannot do it" (item 3) follows as stated. I checked: `𝒮` is comeagre; `I -> G_I` is continuous on `𝒮`; `I -> f(G_I)` is Borel and invariant under finite changes; `c` is finite because the values are real; first-order sentences define Borel sets; a comeagre set has continuum many points and the classes are countable. Osin's Proposition 2.3 (one comeagre elementary equivalence class) is the model for the last sentence of item 3 and could be cited next to his Corollary 5.5 and Proposition 6.5, which are quoted correctly.

# What I checked

In detail, line by line:
- full-proof: Lemma 1, the space `M`, Lemma 2 (both cases), items 1, 2, 3, and section 5 (sections, the lift of `V` to `V''`, the kernel, the gluing).
- wild-proof: (*), items 1 to 5, the Corollary, finite simple factors.
- same-proof: Lemma 1, section 2 (i) to (iii), convergence of both patterns, profinite completion, item 2 in both directions, item 3.
- page: every table row and every sentence that states mathematics.

Citations compared with the text: Juschenko-Monod Theorem A; Grigorchuk-Medynets Theorem 5.1; Nekrashevych 1.1, 1.2, 3.2, 5.5, 5.6; Elek-Monod last section; Ma Theorem A; Matte Bon 1.2 and 1.5; Reid 1.3; Kassabov-Nikolov Example 1; Cornulier-de la Harpe Theorem 13; Bieri-Cornulier-Guyot-Strebel section 5; Osin 2.3, 5.5, 6.5; Nikolov-Segal introduction.

Calculation (reader/chk_alt.py, Schreier-Sims, under one second): the first pattern generates `Alt(n)` for n = 5, 7, 9, 11, 13. The second generates `Alt(n)` for n = 9, 11, 13, 15 and every choice of three lengths that differ by at most 2. All generators are even.

Not checked: Theorem A of `spectrum-of-a-group` (used as given); Dixon-Mortimer section 8.2 (from memory it says what is used); Pyber, Champetier, Thomas-Velickovic, Kionke-Schesler, Sela, Reinfeldt-Weidmann, Baumslag-Myasnikov-Remeslennikov, Facchini et al. and Goswami (not in the folder); pages linked from page.md that are not in the folder.

Novelty of items 2 and 3 of full: one web search, no earlier source found. Cornulier's Bourbaki text on topological full groups is the most likely place that I could not look into. All five allowed searches are used.

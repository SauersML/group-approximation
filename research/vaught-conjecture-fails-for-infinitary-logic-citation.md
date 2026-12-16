---
rg: 2
id: vaught-conjecture-fails-for-infinitary-logic-citation
kind: route
title: "Import the counterexample to Vaught's conjecture for L_(omega_1, omega) (Lean proof registered at Palomar, not run by us)"
target: vaught-conjecture-fails-for-infinitary-logic
requires: []
---
Citation import, at statement level. This route is as reliable as its source: a formal proof that we have not run.

**Source.** Registry entry PALOMAR-2026-10-07-000001, github.com/cameronfreer/vaught-conjecture-palomar at commit `032ccb7a25b0ff6227128aa0aeba549c5901ea9a`, statement in `Palomar/Challenge.lean`, proof in `Palomar/Solution.lean`. The entry records a successful run of Lean and of two further proof checkers on 6 October 2026.

**From the Lean statement to the claim.** The file defines formulas with countable conjunctions and disjunctions, their meaning in a structure, and the space of all relational structures on the natural numbers with the product topology. `independent_challenge` asserts a relational language with countably many symbols and a sentence `φ` with three properties: the set of isomorphism classes of its models on the natural numbers has cardinality `ℵ_1`; no structure on a finite set, the empty one included, satisfies it; no nonempty perfect set of models consists of pairwise nonisomorphic ones. These are points 1 and 2.

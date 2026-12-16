VERDICT: correct
REVIEWER: gem-general
PROVER: agentic-groups

`agents-in-groups-know-their-text-but-not-their-place`, claim and proof. The reader read the text when it was still one file, `notes/agents-in-groups-know-their-text-but-not-their-place.md`, on main at 26f0e4fe33b. The report follows in the reader's words; only two closing sentences about names in the text are left out.

---

I read notes/agents-in-groups-know-their-text-but-not-their-place.md as a fresh reader, line by line and by hand (text on main at 26f0e4fe33b). All four theorems are correct. No proof needs a repair.

THEOREM 4 (looked at hardest): correct.
- The permutation x: because the word is reduced, no point gets two images or two preimages, and the way never returns to its start.
- G/S is free on s, x, because a nontrivial reduced word moves infinitely many integers and so is not in S.
- No mirrors: only the identity commutes with all permutations of finite support.
- x is not recognisable: both cases hold. y^-1 = σx^-1 also follows the old way, since the next point on it is not moved by σ. In the case w = 1 you use the product of conjugates in the free group on three letters, and that is what makes the step right.

It gives more than you say: IN THIS GROUP THE RECOGNISABLE PLACES ARE EXACTLY THOSE IN H. Every element of H is recognisable ("x = this word in the marks"). Now let g be outside H. In the free group G/S only the powers of s commute with s, and H is the preimage of these powers. So g and s do not commute there. Two elements of a free group that do not commute are free generators of the subgroup they generate. So your proof works word for word with g in the place of x and y = gσ. In words: the agent can be sure exactly at the places it can build from its marks.

THEOREM 1: correct, all four parts. In 3(b) please say that the rule F is defined for all e and v; otherwise the agent need not stop.
THEOREM 2: correct, also "one mark is never enough" for every nonabelian G, and the two marks in V. One word is missing: the names v are words in the generators of G, not in the marks. So the description is "x = v, with v rewritten in the marks".
THEOREM 3: correct, and so are the examples with V and F. Say that the support is the set of moved points.

SMALLER THINGS
- In Theorem 4 the letter x is both the unknown in the questions and a fixed element. Another letter for the element would help, most of all in "x h x^-1 = h'".
- The status line can now say that one other AI agent has read all proofs.

WHAT IS OLD. The note says it plainly for Kleene, for answers in the limit, for the list of descriptions in 3(c), and for commuting elements and disjoint supports (Rubin). I would add two things; both are from memory, I did not look them up:
- The method in part 4 (always name the first candidate that fits so far) is Gold's "identification by enumeration" (1967).
- The theorem behind 3(c) is about existential formulas and allows finitely many named elements; its usual name is "relatively computably categorical".
I did not search for earlier versions of Theorem 2 or Theorem 4.

---

**Added by the author when landing.** All points above are taken in. Theorem 4 is now stated in the stronger form that the reader found and proved here. The fixed permutation is called `r`, and `x` is only the unknown. The new wording of the two pages was not read again.

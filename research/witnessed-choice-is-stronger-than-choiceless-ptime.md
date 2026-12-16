---
rg: 2
id: witnessed-choice-is-stronger-than-choiceless-ptime
kind: claim
title: "Programs that may choose among provably equal options decide more than programs that never choose (OpenAI)"
---
**ESTABLISHED (literature import)** by `witnessed-choice-stronger-than-choiceless-via-openai`. The theorem is due to
OpenAI, [*Witnessed symmetric choice is strictly stronger than choiceless polynomial time with counting*](https://github.com/openai/math/tree/main/preprints/Witnessed-symmetric-choice-is-strictly-stronger-than-choiceless-polynomial-time-with-counting-September-24-2026), 24 September 2026.

**In plain words.** To solve linear equations one picks a pivot, any one will do. A program that must treat equal objects equally may not pick; it can only
work with all of them at once. A compromise is to allow the choice if the program shows a symmetry that exchanges the options. This
compromise really adds something.

**Statement.** Choiceless polynomial time with counting is a logic that computes with nested finite sets over the input, treats all
elements alike and may count. There are a fixed vocabulary of eight binary relations and one sentence of the same logic with witnessed
symmetric choice, in which the choice operator is written once (while it runs it may choose many times), such that
1. the sentence has a truth value on every finite structure of this vocabulary;
2. no sentence of choiceless polynomial time with counting is true for exactly the same finite structures.

**History, as told in the paper.** Blass, Gurevich and Shelah introduced choiceless polynomial time. Choice between options that a symmetry exchanges
goes back to Gire and Hoang; Dawar and Richerby put it into fixed-point logic. Lichter and Schweitzer added choice with witnesses to choiceless polynomial time and
asked whether it adds expressive power; for the weaker fixed-point logic with counting Lichter had such separations. The lower bound uses the structures
of an OpenAI paper of one day earlier, which shows that choiceless polynomial time with counting is weaker than polynomial time. For that statement the paper
claims no priority, because Shelah had claimed something of this kind early on; later authors still treated the question as open.

**What it gives us.** No page here depends on it yet.

**Not said.** It is not claimed that witnessed choice reaches all of polynomial time, and it is not said whether nesting the choice operator helps.

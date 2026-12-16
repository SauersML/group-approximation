---
rg: 2
id: choiceless-polynomial-time-misses-ptime
kind: claim
title: "Choiceless polynomial time with counting does not contain every polynomial-time property of finite structures: solving some linear systems over three elements is missing (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Choiceless polynomial time with counting does not capture polynomial time*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Choiceless-polynomial-time-with-counting-does-not-capture-polynomial-time-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.

**Statement.** There is a property `Q` of finite structures with eight binary relations, invariant under isomorphism, that an ordinary algorithm decides in polynomial time from any listing of the structure, but that no program of choiceless polynomial time with counting decides. Such a program works on
the structure without an order: it may build sets, sets of sets and so on, and count them, but it may never pick one of several elements that look alike. Both its running time and the number of sets that it builds, with all their members, are bounded by a polynomial. `Q` says that a system of linear equations over the field with three elements, read off from the structure, has a solution.

**The question it answers.** A conjecture of Blass, Gurevich and Shelah. The paper reports that early work of Shelah claimed such a result for extensions with counting, that later authors went on to state the question as open, and that its own proof does not use this claim.

**What it gives us.** Gaussian elimination makes choices, and in general they cannot be avoided by building all possibilities at once within polynomial bounds. So on finite structures, for example on graphs, there is a difference between a procedure that is canonical in every single step and one that may use a list of the elements on the way, even if the final
answer of the second one does not depend on the list.

**What it leaves open.** Whether some logic captures polynomial time at all. By the paper the property `Q` is expressible in two known logics with linear algebra built in.

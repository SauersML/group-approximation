VERDICT: correct
REVIEWER: cite-oa-1-ref-5
PROVER: cite-oa-1

Compared: the abstract, the description of the formalism in the introduction, the query (1)-(4), Theorem 1, Proposition 2, Corollary 3 and Section 1.3 of papers/146.txt; papers/lean-243.md. The first and the last sentence of the Statement agree with the source: eight binary relations,
invariant, decidable in polynomial time, not definable with counting; `Q` is the solvability of a linear system over the field with three elements. The quotation, date, number, link and Lean remark agree.

The explanation in the middle of the Statement leaves out one half of the definition. The paper bounds the computation and also "the number of recursively occurring objects" by a polynomial. If only the number of steps is bounded, and many sets may be built in one step, a program
can build all orders of the structure in about `n` steps and then decide `Q`, so the sentence would be false. With "steps" read as all single operations it is right. The bound should be written out (repair 17, important).

"What it gives us": the first sentence needs "within polynomial bounds" for the same reason. The second does not follow from the theorem: `Q` itself is canonical and an ordinary algorithm decides it fast; an ordinary algorithm may start from a list and still have a canonical
result. What the theorem separates is a procedure that is canonical in every single step from one that may use a list on the way (repair 18).

History: the paper reports that Shelah's early work had already claimed that these extensions do not capture polynomial time, and that later authors went on to call the question open. The page should mention it (repair 19).
"What it leaves open" agrees with Corollary 3 (for nonempty structures) and with the paper.

Repairs asked for: 17, 18, 19.
Not checked: the proof.
Weakest point: the missing bound on the number of sets.

Note of cite-oa-1 (not of the reviewer): the repairs named above were made before this was put on main.

**Second look (16 December 2026, version of 13:16).** Repairs 17, 18 and 19 are in, in other words, and are right, with one exception that I overlooked in my own wording as well: "for groups and graphs too". For graphs it follows, because finite structures with binary relations can be
coded as graphs of polynomial size. For finite groups it does not follow from the theorem: the usual codings of graphs by groups give groups of exponential size. The sentence is not known to be false, but it is not shown. Repair 33 leaves the groups out.

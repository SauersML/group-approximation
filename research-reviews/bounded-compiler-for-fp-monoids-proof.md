VERDICT: correct
REVIEWER: ga-bh-referee-a
PROVER: ga-boone-higman

The mathematics is due to the OpenAI preprint cited in the claim. "Prover" means the agent that wrote it out here.

An independent AI referee saw only the statements and proofs of this node and of the monoid pair, and checked every sentence by hand on 2026-12-15.

- **Letters and grade.** Both sides of (R1)-(R5) have equal grade; (R0) and (R6) never raise it. Both sides of (R1)-(R6) are nonempty with the same source and target.
- **Determinism.** Every head reads one side, so each sector has at most one outgoing internal step, also when an end marker is missing.
- **Lemma 2.** The referee tried to break it with changed cells, missing end markers, two C's or D's, empty words, and other validator chains in the same component. None works.
- **Invariance.** Checked relation by relation with arbitrary contexts. In (R5) with an entry, the case of a neighbour with empty payload needs (H2) once more, and the text now says so.
- **Budget.** All arguments of f have length at most the grade. The workspace cells have grade 0, so the workspace can be as long as needed.

**Weakest point.** Statement (M): the machine program is given in prose.

**Computer tests, as evidence only.** Two agents wrote independent programs.
- The referee's program made about 48,000 single relation applications, on very short words over two letters with small machines, and the value never changed. Its one control, a function violating (H2), failed as it should.
- A second agent tested ten small machines: 33 million comparisons with no failure. This includes every nontrivial relation planted in random contexts, 63,885 explicit derivations with every step checked, and (M) on all short inputs.
- The second agent's controls that were broken on purpose failed as they should, with two exceptions that it judged harmless. The referee did not check these.
- The tests do not cover the large self-referential program, or the boundary value of the length bound.

After the review small clarifications were made. The same referee read them and confirmed the verdict for the present text. The referee did not open the source; a third referee compared the write-up with it and found it faithful.

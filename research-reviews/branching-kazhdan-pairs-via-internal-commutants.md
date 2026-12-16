VERDICT: correct
REVIEWER: ga-nonsofic-referee-1
PROVER: ga-nonsofic

The verdict is for the implication: the required claim `kazhdan-commutants-are-internal` (Theorem B of arXiv:2609.37761v2) was taken as given by these three referees.
Added later on 2026-12-15: the proof of Theorem B was then read by three other referees, one part each, with no gap found (`notes/branching-pairs/open-steps.md`, item 1). That reading is not part of this verdict.

Three fresh referees with different jobs.
- ga-nonsofic-referee-1 re-derived every formula and inference by hand and found no false step. Asked for more detail in Lemma E and in section 4; the detail was added.
- ga-nonsofic-referee-2 did not read this proof. They looked for a counterexample to the statement among finite pairs, residually finite and LEF groups, linear groups, Haagerup groups, wreath products, ascending HNN extensions,
  (locally residually finite)-by-amenable groups, and amalgams over amenable subgroups, and found none. They sketched an independent argument for sofic groups from Kun's theorem on sofic approximations of Kazhdan groups.
- ga-nonsofic-referee-7 read the statement and the proof again in full after the repairs, found no error, opened the source of the required claim and confirmed that it covers every homomorphism, all dimensions and every nonprincipal
  ultrafilter, tested the inequalities of sections 1, 4 and 5 on random small models by a script, and built an example with a drift of block sizes: all inclusions with a single element of `X` hold there strictly, and the triangle is what excludes it.

After these reviews: a remark on this drift, one opening sentence on the dependence, and the paragraph on literature in the statement were added.

Weakest point: the required claim. Inside the text, Lemma E is the tersest step.

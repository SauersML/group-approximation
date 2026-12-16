VERDICT: correct
REVIEWER: ga-audit
PROVER: not named in the graph (added 2026-09-12 in commit 620bfdea1)

Date: 2026-12-16. One reading by an agent that did not write the proof. This is not a report by a human referee, and there is no Lean proof.

**Checked.** All of it. Lemma A: a trace-preserving copy of the smaller crossed product, on which the sofic embedding restricts. Lemma B: the sign conventions of co-induction, and that evaluation at 1 is equivariant. Part 2: the cocycle identities, covariance, and that the trace of `f u_g` vanishes for `g != 1` because `g t_i = t_i` forces `g = 1`; that diagonal goes to diagonal and permutation to permutation. Part 3: the free version, where the group is infinite because amenable groups have only sofic actions.

**Sources compared.** Paunescu, arXiv:1002.0605, Definition 1.4 and Proposition 3.4 ("Amenable groups are in S").

**Weakest point.** None found. The result is for actions on standard probability spaces and countable groups, as the claim says.

**Not checked.** Nothing further.

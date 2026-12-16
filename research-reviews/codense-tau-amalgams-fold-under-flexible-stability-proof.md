VERDICT: correct
REVIEWER: ga-audit
PROVER: not named in the graph (added 2026-09-13 in commit ccce23968)

Date: 2026-12-16. One reading by an agent that did not write the proof. This is not a report by a human referee, and there is no Lean proof.

**Checked.** The whole proof: the identity for the swap vector and its almost invariance under the edge group; the use of the uniform gap for the edge group on the finite quotients of the vertex group, which needs co-density; the closing step that makes the two actions agree; the gluing; and the conclusion that the double is not sofic.

**Sources compared.** Bowen and Burton, arXiv:1906.02172, Definition 1.3 and the definition of flexible stability after it, for the exact notion that is used.

**Weakest point.** Flexible stability of the vertex group is a hypothesis. Where it is not known, for example for 3 by 3 matrices, the result stays conditional, and the claim says so.

**Not checked.** Nothing further.

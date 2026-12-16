---
rg: 2
id: kadison-similarity-problem-has-a-positive-answer
kind: claim
title: Every bounded unital homomorphism from a unital C*-algebra into B(H) is similar to a *-homomorphism
---

**ESTABLISHED (2026-12-16)** by citation, through `kadison-similarity-via-openai`. This is a theorem of OpenAI, 23 September 2026, a preprint. We found no Lean proof of it on OpenAI's list. It answers Kadison's similarity problem of 1955.

**Statement.** Let `A` be a unital complex C*-algebra, `H` a complex Hilbert space and `π : A → B(H)` a bounded, complex-linear, unital algebra homomorphism. Then there is a bounded operator `S` on `H` with bounded inverse such that `a ↦ S π(a) S⁻¹` is a `*`-homomorphism.

No separability, nuclearity or continuity beyond boundedness is assumed. The operator `S` may depend on `π`, and the theorem gives no bound for `‖S‖ ‖S⁻¹‖`.

**Next to Dixmier's problem.** By `unitarizable-discrete-groups-are-amenable`, every non-amenable discrete group `G` has a uniformly bounded representation that is not similar to a unitary one. There is no contradiction: such a representation `π` extends to a bounded unital homomorphism on `ℓ¹(G)`, but it has no bounded linear extension to the group C*-algebra `C*(G)`. The span of the group elements is dense in `C*(G)`, so such an extension would be a unital homomorphism. By the present theorem it would be similar to a `*`-homomorphism, and the same similarity would make every `π(g)` unitary, a contradiction. This is Section 6 of the source cited in `dixmier-unitarizability-via-openai`.

---
rg: 2
id: fpbs-l2-gap-baire-dichotomy-via-operator-gap
kind: route
title: "There are no failures of the l2 gap, so by Baire some uniform patch exists in every closed set"
target: fpbs-l2-gap-baire-dichotomy
requires:
  - fpbs-operator-threshold-exceeds-pc
  - fpbs-l2-gap-class-closed-under-local-limits
---

Notation as in the claim. All members of `X = X_{k,eta}` are infinite nonamenable groups. By `fpbs-operator-threshold-exceeds-pc` each of them has `p_c < p_(2->2)`, that is, `X` is contained in `C_2`.

**The sets `U_{M,delta}`.** If `p_c(G) + delta > 1`, the operator is not defined, and `G` is not in `U_{M,delta}`. So with `Gamma_M(G) = sup{p : ||T_p|| <= M}` the set `U_{M,delta}` consists of all `G` with `Gamma_M(G) - p_c(G) >= delta`. These sets are closed in `X`, by `fpbs-l2-gap-class-closed-under-local-limits`. They grow when `M` grows and when `delta` shrinks, because the entries of `T_p` do not decrease in `p`. And `X` is the union of the sets `U_{n,1/n}`, `n >= 1`: if `G` is in `C_2`, choose `delta > 0` with
`p_c + delta < p_(2->2)` and let `n` be at least `1/delta` and at least the norm of `T_(p_c+delta)`.

**Item 1.** Let `Y` be a nonempty closed subset of `X`. It is a compact metrizable space and the union of the closed sets `Y ∩ U_{n,1/n}`. By Baire's theorem one of them contains a nonempty relatively open subset of `Y`. This is (a). And (b) is false, because `Y \ C_2` is empty and `Y` is not.

**Item 2.** By item 1 the iteration removes something from every nonempty closed set. The closed sets that appear decrease strictly until the empty set is reached, and in a compact metrizable space such a chain is countable. So the kernel `K_{k,eta}` is empty. The first two points say that `X \ C_2`, which is empty, is contained in it, and that both sides
of the equivalence are true; the third has a false assumption; the fourth holds because all of `X` is in `C_2` and `p_(2->2) <= p_u`.

**Item 3.** If `X` is contained in one `U_{M,delta}`, all of `X` is removed in the first step. If the first derivative is empty, `X` is covered by relatively open sets each of which lies in some `U_{M,delta}`; by compactness finitely many suffice, and one takes the largest `M` and the smallest `delta`.

**Not proved.** Whether the first derivative is empty, that is, whether one can choose the constants uniformly (`fpbs-uniform-l2-gap-marked-groups`). The paper of OpenAI says that its bounds may depend on the graph.

**Reading.** One AI agent that had not written this route read it on 16 December 2026 and found no wrong step. Its corrections were worked in afterwards and have not been read again.

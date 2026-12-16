---
rg: 2
id: wise-and-wiegold-direct-power-predictions-clash
kind: claim
title: Two printed predictions about generators of direct powers contradict each other on every infinite hyperbolic group without finite quotients
distinct_from:
  bounded-direct-power-rank-needs-separated-tuples: that is the criterion for bounded generator numbers of direct powers; this compares two printed predictions and does not decide which one fails
  hyperbolic-group-without-finite-quotients: that is the existence of the group; this is a consequence for direct powers
---

Write `d(G)` for the smallest number of generators of `G`. Two predictions are in
print.

- **Wise** (*The rank of a direct power of a small-cancellation group*, Geom.
  Dedicata 94, 2002; also Question 1.16 in Bestvina's *Questions in Geometric
  Group Theory*, version of July 2004, from which we quote): "Conjecture. If G is
  word-hyperbolic then lim n→∞ rank(G^n) = ∞." Here `G` has to be nontrivial.
- **Stewart and Wiegold** (*Growth sequences of finitely generated groups II*,
  Bull. Austral. Math. Soc. 40, 1989, page 323), printed as a problem: "The most
  important and apparently quite unattackable problem left is this: if G has no
  finite images other that [sic] the identity, prove that d(G^n) = d(G^{n+1}) for
  all large enough n."

**Theorem.**

1. The two predictions cannot both be true.
2. Wise's conjecture holds for all nontrivial hyperbolic groups if and only if
   every nontrivial hyperbolic group without nontrivial finite quotients is a
   counterexample to the statement of Stewart and Wiegold.

As long as every hyperbolic group might have been residually finite, the two
predictions could live together. They no longer can, because infinite hyperbolic
groups without nontrivial finite quotients exist
(`hyperbolic-group-without-finite-quotients`).

**What stays open.** At least one of the two fails. We do not know which one, or
whether both do. For a single infinite hyperbolic group `H` without nontrivial
finite quotients exactly one of them fails, and by
`bounded-direct-power-rank-needs-separated-tuples` the question is: is there a `k`
such that `H^k` contains arbitrarily large finite sets of tuples that stay
pairwise different in every nontrivial quotient of `H`? We do not continue this.

## Status

Proved in `wise-and-wiegold-direct-power-predictions-clash-proof`, read by one AI
reader. No human expert has checked it. The proof is short; the weight lies in
the existence of the group, which rests on a preprint of OpenAI (23 September
2026, with a Lean proof) and a theorem of Kapovich and Wise. We searched the web
for the two predictions together and for growth sequences of groups without
finite quotients, and found no earlier remark of this kind and no answer to
either prediction. We saw only the abstract of Wise's paper.

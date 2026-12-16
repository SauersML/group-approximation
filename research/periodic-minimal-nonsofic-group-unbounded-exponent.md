---
rg: 2
id: periodic-minimal-nonsofic-group-unbounded-exponent
kind: claim
title: There is a finitely generated infinite simple periodic nonsofic group of unbounded exponent all of whose proper subgroups are finite
distinct_from:
  ersoy-nonsofic-tarski-monsters: the periodic minimal nonsofic groups there have finite exponent p or p^m; this one has unbounded exponent. The periodic nonsofic group of unbounded exponent in Ersoy's paper (Corollary 4.3) is not minimal.
  periodic-minimal-nonsofic-unbounded-exponent: that is a second and stronger answer to the same printed question, found independently; this is the first one, a direct quotient of a torsion-free hyperbolic group.
  kazhdan-hyperbolic-group-with-no-sofic-quotient: that is a hyperbolic group and it is torsion-free; this is a periodic quotient of such a group.
---
**Statement.** Let `H` be a nontrivial torsion-free hyperbolic group without nontrivial sofic
quotients. Then `H` has a quotient `Q` such that

1. `Q` is infinite and simple, and every proper subgroup of `Q` is finite;
2. `Q` is periodic, and the orders of its elements are unbounded;
3. `Q` is not sofic.

Such a group `H` exists (`kazhdan-hyperbolic-group-with-no-sofic-quotient`). So there is a periodic
minimal nonsofic group of unbounded exponent. A nonsofic group is *minimal nonsofic* if all its proper
subgroups are sofic. If `H` has property (T), so has `Q`.

**The questions it answers.** K. Ersoy, *Non-sofic Tarski monsters*, arXiv:2610.42140v1, Question 6.3:
"Does there exist a periodic minimal non-sofic group of unbounded exponent?" Yes. This is Question 1.6
of the earlier paper of the same author, arXiv:2604.19174, in the form: "Let G be a periodic minimal
non-sofic group. Must G have bounded exponent?" So the answer to that form is no. We found no earlier
answer in arXiv and web searches on 2026-12-15. A stronger form, with continuum many groups in which every
nontrivial proper subgroup has prime order, is `periodic-minimal-nonsofic-unbounded-exponent`.

**What it rests on.** The passage from `H` to `Q` is Olshanskii's construction (1993) as modified by Ozawa (2004). That the
orders are unbounded is not in the statement of Ozawa's Theorem 1; it comes from its proof, which is a
sketch. Kulikova (2023) also records the freedom to choose the exponents. The existence of `H` rests on the preprint of H. Sandhu and A. Thom, arXiv:2610.24836, which is
not refereed. So the answer is conditional on that preprint.

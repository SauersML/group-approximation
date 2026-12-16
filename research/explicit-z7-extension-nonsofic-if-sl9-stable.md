---
rg: 2
id: explicit-z7-extension-nonsofic-if-sl9-stable
kind: claim
title: An explicit finitely presented central extension by Z/7 of a residually finite group is not residually finite, and is nonsofic if SL_9(Z[1/2]) is flexibly stable
---

**The group.** Let `D` be a central division algebra of degree 3 over the rationals that is ramified at 2 (for example exactly at 2 and 3), `O` a maximal order of `D`, and

`Q = SL_9(Z[1/2])`,  `M = {x in O[1/2] : nrd(x) = 1}`,

embedded in `Q` by left multiplication on `O[1/2]`, a free module of rank 9 over `Z[1/2]`. The completion `D_2` is a division algebra with residue field `F_8`. Reduction to the residue field gives a homomorphism `chi : M -> F_8^* = Z/7`. Let `j` generate a cyclic group of order 7 and put

`E = < Q x <j>, z | z j z^(-1) = j,  z m z^(-1) = m j^(chi(m)) for m in M >`.

**Statement.**

1. `E` is finitely presented, `j` has order 7 and is central in `E`, and `E/<j>` is residually finite.
2. `j` is trivial in every finite quotient of `E`. So `E` is not residually finite.
3. If `Q` is flexibly stable in permutations, then `E` is not sofic.

*Flexibly stable* means: for every sofic approximation of `Q` on finite sets `V_n` there are finite sets `W_n` containing `V_n` with `|W_n|/|V_n| -> 1` and actions of `Q` on `W_n` that agree asymptotically, at every element of `Q`, with the approximation extended by the identity. This follows from Definition 1.4 of Bowen and Burton, https://arxiv.org/abs/1906.02172, by extending the actions trivially to a common larger set.

**Status.** It is not known whether `SL_9(Z[1/2])` is flexibly stable. Thom, https://arxiv.org/abs/2612.24298 (15 December 2026, not refereed), proves flexible stability of `SL(d,Z)` for `d >= 6` and announces extensions to arithmetic groups over number fields; the announcement does not mention `S`-arithmetic groups. The same paper gives nonsofic central extensions of `Sp(2g,Z)` by `Z/m` for `g >= 5`, `m >= 3`,
so the existence of nonsofic groups with finite central kernel and residually finite quotient no longer depends on the present example. An example of the present type over `SL_6(Z)`, where stability is available, is in `hnn-over-noncongruence-kernel-is-nonsofic`.

**Comparison.** Gohla and Thom, https://arxiv.org/abs/2403.09582, Theorem 3.13, prove a statement of the same shape for extensions of Deligne type, using cosystolic expansion and assuming only stability in finite actions, which is weaker than flexible stability. Here the extension is not of that type and the proof is short: the class comes from the homomorphism `chi` on the subgroup `M`, and the finite quotients of `Q`
do not see it because they have no information at the prime 2.

---
rg: 2
id: hill-extensions-over-sl6z-are-nonsofic
kind: claim
title: For d >= 6 and every n >= 2 some finite-index subgroup of SL(d,Z) has a nonsofic central extension by Z/n, finitely presented and with property (T) (given Section 2 of Thom's preprint)
distinct_from:
  hill-arithmetic-groups-have-persistent-extensions: that is Hill's theorem that the extensions are not residually finite; this shows that for SL(d,Z), d >= 6, they are not sofic.
  thom-deligne-extensions-nonsofic-in-genus-at-least-5: that has kernels of order m >= 3 over Sp(2g,Z); here every order n >= 2 occurs, over finite-index subgroups of SL(d,Z).
  sl3z-nonsofic-action-or-fp-sofic-non-rf-kazhdan: that leaves open whether such extensions are sofic; this decides it for d >= 6, given the preprint.
---

**Statement.** Let `d >= 6` and `n >= 2`. Let `1 -> Z/n -> E -> Upsilon -> 1` be a central extension of a finite-index subgroup `Upsilon` of `SL(d,Z)` such that every subgroup of finite index in `E` contains `Z/n`. Such extensions exist by Hill (`hill-arithmetic-groups-have-persistent-extensions`).

1. `E` is finitely presented, has property (T) and is not sofic.
2. Every homomorphism from `E` to a sofic group kills `Z/n`. So `Upsilon` is the largest sofic quotient of `E`.
3. Choose lifts `t(q) in E` of the `q in Upsilon`, and let `t(h)t(q) = c(h,q) t(hq)` with `c(h,q) in Z/n`. The action of `Upsilon` on `(Z/n)^Upsilon` modulo constants, with Haar measure, given by `(h.f)(q) = f(h^(-1)q) + c(h, h^(-1)q)`, is not sofic in the sense of `op-finite-extension-sofic-iff-section-action-sofic`.

**Trust.** Item 1 (nonsoficity), item 2 and item 3 depend on `finite-by-sl6z-lattice-sofic-iff-rf`, and so on Section 2 of Thom, https://arxiv.org/abs/2612.24298, which is not refereed.

**Remarks.** Kernels of order 2 occur here. For Deligne's extensions of `Sp(2g,Z)` the quotient with kernel of order 2 is residually finite (last paragraph of Section 5.2 of the preprint). Hill's theorem does not name the subgroup `Upsilon`, so these groups are less explicit than Deligne's.

**The printed question.** Arzhantseva, Berlai, Finn-Sell and Glebsky, https://arxiv.org/abs/1802.04688, Question 4.1, ask whether `G` is sofic (respectively hyperlinear) if `N` is a finite cyclic normal subgroup and `G/N` is sofic (respectively hyperlinear), and add: "Even the case when |N| = 2 seems to be open." For sofic groups the answer no is Thom's, not ours. For `g >= 5` let `E_g` be Deligne's extension of `Sp(2g,Z)` and `Z` its kernel. By the remark after Corollary C of the preprint `E_g/mZ` is not sofic for `m >= 3`, and `Sp(2g,Z)` is residually finite. Order 2 follows from the same page of the preprint in one line: `E_g/4Z` is not sofic, `E_g/2Z` is residually finite, and the kernel of `E_g/4Z -> E_g/2Z` has order 2. This page only adds other examples, over subgroups of `SL(d,Z)`. For hyperlinear groups the preprint announces (p. 11) a theorem of A. Dogon that `E_8` is not hyperlinear, in preparation. If it holds, some `E_8/mZ` is not hyperlinear, because limits of hyperlinear groups are hyperlinear, and the answer is no there too.

**Literature.** Two web searches on 2026-12-15 found no statement of this. The closest results are the conditional ones of Gohla and Thom, https://arxiv.org/abs/2403.09582, Theorem 3.13, and Chapman, Dikstein and Lubotzky, https://arxiv.org/abs/2410.02913, for `p`-adic symplectic lattices. Thom's preprint announces, without proof, stability for arithmetic subgroups of relative rank at least three. This is not a priority claim.

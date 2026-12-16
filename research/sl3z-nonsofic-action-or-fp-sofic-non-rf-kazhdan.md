---
rg: 2
id: sl3z-nonsofic-action-or-fp-sofic-non-rf-kazhdan
kind: claim
title: Either SL_3(Z) has a free mixing nonsofic action, or some finitely presented sofic group with property (T) is not residually finite
distinct_from:
  sl3z-admits-nonsofic-action: that is the first alternative alone, which is open; this proves that it or the second alternative holds.
  fp-sofic-kazhdan-group-not-residually-finite: that is the second alternative alone, which is open; this proves that it or the first alternative holds.
  sp10z-overgroups-have-mixing-nonsofic-actions: that settles the first alternative for groups containing Sp(10,Z), given a preprint of Thom; this concerns SL_3(Z), where flexible stability is not known (only its uniform version is, by Becker and Chapman, https://arxiv.org/abs/2005.06652), and uses no preprint.
  nonsofic-finite-extension-gives-mixing-action: that is the general implication used here; this applies it to extensions that are known not to be residually finite.
---

**Setting.** For `n >= 2` let `Upsilon` be a subgroup of finite index in `SL_3(Z)` and `1 -> Z/n -> E -> Upsilon -> 1` a central extension such that every finite-index subgroup of `E` contains `Z/n`. These exist for every `n >= 2` by Hill (`hill-arithmetic-groups-have-persistent-extensions`). Let `c : Upsilon x Upsilon -> Z/n` be the 2-cocycle of `E` for some choice of lifts `t`, so `t(h)t(q) = c(h,q)t(hq)`. Let `K` be the compact abelian group `(Z/n)^Upsilon` modulo the constant functions, with Haar measure, and let `Upsilon` act on `K` by the affine maps

`(h.f)(q) = f(h^(-1)q) + c(h, h^(-1)q)`.

**Statement.** Let `n >= 2` and let `Upsilon`, `E` and `K` be as above.

1. `E` is finitely presented, has property (T) and is not residually finite.
2. If the action of `Upsilon` on `K` is sofic, then `E` is sofic. By item 1 this answers Open problem 6.1 of Alekseev and Thom, https://arxiv.org/abs/2608.05362, positively.
3. If the action of `Upsilon` on `K` is not sofic, then every countable group containing `Upsilon`, in particular `SL_3(Z)`, has an essentially free mixing p.m.p. action that is not sofic.
4. Hence at least one of `sl3z-admits-nonsofic-action` and `fp-sofic-kazhdan-group-not-residually-finite` is true.
5. If every essentially free p.m.p. action of `SL_3(Z)` is sofic, then every group `W` with a finite normal subgroup `N` such that `W/N` is isomorphic to a finite-index subgroup of `SL_3(Z)` is sofic.

**Meaning of sofic.** For the action on `K`, *sofic* is meant as in `op-finite-extension-sofic-iff-section-action-sofic`. The nonsofic actions in items 3 and 4 are not sofic in that sense and not sofic in the sense of Paunescu, https://arxiv.org/abs/1002.0605, Definition 1.4. In item 5 the hypothesis may be read in either sense.

**Other groups.** The same holds, with the same proof, if `SL_3(Z)` is replaced by an arithmetic subgroup `Gamma` with property (T) of any group `G` in Hill's theorem, for example `SL_d(Z)` for `d >= 3` and `Sp_2g(Z)` for `g >= 2`.

**What it means.** Both alternatives are open questions, and a negative answer to either one gives a positive answer to the other. Nothing here shows that they exclude each other. For `Sp_2g(Z)` with `g >= 5` and `SL_d(Z)` with `d >= 6` the first one holds if Thom, https://arxiv.org/abs/2612.24298 (15 December 2026, not refereed), is right (`sp10z-overgroups-have-mixing-nonsofic-actions`, `sl6z-has-nonsofic-doubles-and-mixing-actions`). For `SL_d(Z)`, `d >= 6`, the action on `K` itself is then not sofic, and no `E` as above is sofic (`hill-extensions-over-sl6z-are-nonsofic`), so these extensions do not give the second alternative there. That paper announces, without proof, an extension of its stability theorem to relative rank at least three, which would not include `SL_3(Z)`.

**What does not follow.** It is not decided which alternative holds for `SL_3(Z)`. Nothing is said about hyperlinearity.

**Literature.** Two web searches on 2026-12-15 found no statement of this alternative. The closest work is Gohla and Thom, https://arxiv.org/abs/2403.09582. For a residually finite group `Gamma` of finite type with a cosystolic inequality in degree two and a central extension `Gamma~` by a finite group `A` that is not residually finite, they prove: if `Gamma` is stable in finite actions, then `Gamma~` is not sofic (Theorem 3.13), the action of `Gamma` on `{0,1}^(Gamma~)/A` is not weakly contained in finite actions, with no assumption on stability (Remark 3.14), and under stability the action of `Gamma` on `{0,1}^(Gamma~)/A` is not sofic (Corollary 3.15). That action is, like `K`, the quotient by `A` of a free action of the extension. Their Remark 3.16 notes that `SL_n(Z)`, `n >= 3`, has actions that are not weakly contained in finite actions, so stability of `SL_3(Z)` in finite actions would give the first alternative directly. Bowen and Burton, https://arxiv.org/abs/1906.02172, get a nonsofic group from flexible stability of `PSL_d(Z)` for one `d >= 5`. This is not a priority claim.

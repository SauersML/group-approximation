---
rg: 2
id: weakly-sofic-not-c-linear-sofic-via-elek-group
kind: route
title: Elek's elementary group over the group ring of a double is weakly sofic
target: weakly-sofic-not-c-linear-sofic
requires: [residually-p-by-rf-group-ring-units-weakly-sofic, el80-over-double-ring-is-not-char-zero-linear-sofic]
---

Let `H = EL_3(F_2[x_1,x_2,x_3])`, `G = EL_3(F_2[x_1^(+-1),x_2^(+-1),x_3^(+-1)]) rtimes SL_3(Z)`, `D = G *_H G` and
`Gamma = EL_80(F_(2^20)[D])`, as in the second requirement. Here `H` lies in the
first factor of `G`, and `M` in `SL_3(Z)` acts by `x^v -> x^(Mv)`.

1. **`G` is residually finite.** The Laurent polynomial ring is a finitely generated ring, so its elementary group of `3 x 3` matrices is
   finitely generated. It is linear over a field, hence residually finite by Malcev's theorem. `SL_3(Z)` is residually finite. A semidirect
   product of a finitely generated residually finite normal subgroup with a residually finite group is residually finite.
2. **`Gamma` is weakly sofic.** Apply the first requirement to the double `D`, with `k = F_(2^20)` and `m = 80`, and pass to the
   subgroup `Gamma` of `GL_80(k[D])`.
3. **`Gamma` is not linear sofic over `C`.** This is the second requirement.

So `Gamma` is a finitely generated weakly sofic group that is not linear sofic over `C`. By Arzhantseva--Paunescu,
arXiv:1212.6780, Theorem 1.3, linear sofic groups are weakly sofic. So the groups that are linear sofic over `C` form a proper subclass of the weakly
sofic groups.

**What this depends on.** The second requirement rests on unrefereed work: Elek's note, Alekseev--Liu--Thom (arXiv:2609.37761), Thom
(arXiv:2609.27795, Theorem 1.3) and Kun--Thom (arXiv:2608.06222, Theorem E). The first requirement uses none of them. If that chain
fails, `Gamma` is still weakly sofic, but the separation is lost.

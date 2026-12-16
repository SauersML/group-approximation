---
rg: 2
id: finitely-presented-kazhdan-mf-with-traces-nonsofic-group
kind: claim
title: "MF with traces does not imply sofic: a finitely presented Kazhdan group has operator-norm matrix models with traces tending to the regular character and is not sofic"
distinct_from:
  weak-mf-does-not-imply-sofic: that separates the weak norm-corona convention, by a group that is not known to have traces; here the matrix models have the traces of the regular representation, so the group is hyperlinear as well.
  nonsofic-hyperlinear-mf-weakly-sofic-group: that puts the same group in the hyperlinear, weak MF and weakly sofic classes by separate models; here one sequence of models is good in operator norm and has the right traces.
  hyperlinear-nonsofic-group: that asks for normalized Hilbert--Schmidt models only.
  nonsofic-reduced-mf-group-finite-amenable-radical: that asks for the reduced C*-algebra to be MF, which is not known to us for this group.
---

Let `K = K_0(Z[1/2])/z(Z)` be the dyadic de Cornulier--Thom group (`dyadic-de-cornulier-thom-group-is-nonsofic`). Then

- `K` is finitely presented and has property (T);
- `K` is MF with traces: there are maps `u_n : K -> U(d_n)` with `||u_n(g)u_n(h) - u_n(gh)|| -> 0` in operator norm for all `g, h`, and
  `tr u_n(g) -> 0` for all `g != 1`;
- `K` is not sofic.

So matrix models that are asymptotically multiplicative in operator norm and have the traces of the regular representation do not produce models by permutations.
In C*-language: the canonical trace of `C*(K)` is an MF trace in the sense of Rainone and Schafhauser, and `K` is not sofic.

**Trust.** Nonsoficity is Theorem A of Burton and Juschenko, arXiv:2612.02968, an unrefereed preprint of December 2026. The second statement is proved in this graph and does not
use it. Property (T) and finite presentation are due to de Cornulier.

**How strong this is.** The definition of MF groups used by Schafhauser (arXiv:2306.02498, Definition 1.1) and by Gao, Kunnawalkam Elayavalli, Manzoor and Patchell
(arXiv:2603.24502) asks for one more condition: the norms of `sum c_g u_n(g)` tend to the norms in `C*_r(K)`. It is not known to us whether `K` has such models. They would make
`C*_r(K)` MF, and `C*_r(K)` is MF exactly when `C*_r(SL_3(Z[1/2]))` is (`de-cornulier-thom-reduced-mf-iff-sl3-reduced-mf`). The conventions with exact representations cannot separate from soficity
(`pure-mf-conventions-imply-sofic`). The full group C*-algebra `C*(K)` is not MF, and not even finite, because `K` contains a Kazhdan group and an element that conjugates it into a proper subgroup of itself
(`maximal-group-cstar-infinite-under-strict-compression`). That such groups have an infinite full C*-algebra is due to Eckhardt, arXiv:2608.28772, Theorem 3.1 with Example 3.2, and passes to larger groups. So the canonical
trace of `C*(K)` is an MF trace on an algebra that is not MF.

**The same for other groups.** Burton and Juschenko state nonsoficity also for `K_0(Z[1/l])/z(Z)`, every prime `l` (Remark 2.3), and for the central quotients
of the rational Jacobi groups of symplectic rank at least 5 (Theorem C). All of them are MF with traces by
`fc-central-quotients-of-rf-groups-are-mf-with-traces`.

DERIVATION
mf-with-traces-nonsofic-via-central-quotient

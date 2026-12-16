---
rg: 2
id: mf-convention-sofic-separation-map
kind: claim
title: Which MF conventions can separate from soficity
root: true
distinct_from:
  countable-group-mf-conventions: that orders the MF conventions among themselves; this locates each of them against soficity.
  nonsofic-mechanism-mf-classification: that classifies the lamp types of one compression mechanism by operator MF; this answers the convention-level question for all groups.
  weak-mf-does-not-imply-sofic: that is the one convention at which a separation is established; this is the whole map, including the conventions that cannot separate.
---

ESTABLISHED.  The question "is there an MF group which is not sofic?" has the
following answer, convention by convention.

| MF convention | against soficity |
| --- | --- |
| operator MF (every equivalent weak norm-corona form) | **separates**: `weak-mf-does-not-imply-sofic` |
| MF with traces: operator-norm models whose normalized traces tend to the regular character | **separates**: `finitely-presented-kazhdan-mf-with-traces-nonsofic-group`, given the preprint arXiv:2612.02968; also by a countable simple group, `mf-with-traces-groups-embed-in-countable-simple-ones` |
| PMatF, trace-free PPermF, trace-PMF, PFF, PPF | **cannot separate**: each forces soficity, `pure-mf-conventions-imply-sofic` |
| MF embedding of the full group C-star algebra | **cannot separate through the known mechanism**: a strict Kazhdan compressor makes the full algebra infinite, `maximal-group-cstar-infinite-under-strict-compression` |
| MF reduced group C-star algebra | **a separation is at least a Q3.4 answer**: visibility off `R_a(G)`, hyperlinearity for finite `R_a(G)`, and the dichotomy `reduced-mf-nonsofic-group-dichotomy` |
| trace-regular MF (GKMP's MF): MF with traces, and the norms on the group ring tend to the reduced norms | **not known**: a nonsofic example is hyperlinear, and it is MF with traces. For the dyadic de Cornulier--Thom group it would make `C*_r(SL_3(Z[1/2]))` MF, by `de-cornulier-thom-reduced-mf-iff-sl3-reduced-mf` |

**The compression mechanism always carries a strict compressor.**  If
`Gamma` is infranormal in `G` and every compressor normalizes `Gamma`, then the
compression semigroup lies in the normalizer and generates `G`, so `Gamma` is
normal.  In the expander-matching criterion, if `t_1 Gamma t_1^(-1) = Gamma`
then `J <= t_1^(-1) Gamma t_1 = Gamma`, so `J = Gamma cap J = 1` and the
criterion is vacuous.

**Upshot.**  The MF-versus-soficity separation is settled at operator MF, and, given arXiv:2612.02968, also at MF with traces.  What is left asks for norms in the reduced C-star algebra.  A separation
is impossible for pure representation conventions, and impossible for the full
group C-star algebra of any group produced by the known nonsoficity mechanism.
At trace-regular MF, and at reduced MF with finite amenable radical, every
nonsofic example is a hyperlinear nonsofic group.  The live reduced-norm target
is `nonsofic-reduced-mf-group-finite-amenable-radical`.

**The full C-star algebra of `K`.** Burton and Juschenko do not use a strict compressor, but `K` contains one, so its full C-star algebra is infinite and not MF; this is in `finitely-presented-kazhdan-mf-with-traces-nonsofic-group`.

**Both directions.** Soficity gives no MF convention: the groups of `finitely-presented-sofic-non-mf` are sofic and not MF at all. All combinations of sofic, hyperlinear, MF and MF with traces
are in `sofic-hyperlinear-mf-and-mf-with-traces-have-eight-regions`. A group that fails every convention is Brin's `2V`, `brin-thompson-2v-fails-every-mf-definition`.

## Attempts

- **From MF with traces to reduced norms, for the same group (2026-12-15): stops at `SL_3(Z[1/2])`.** The models of `K` are sums of irreducible representations of finite quotients of `K_0(Z[1/2])`, twisted by a section. Their traces are
  right, but nothing controls the norms of group-ring elements. By the equivalence above this is exactly the question for `SL_3(Z[1/2])`. Exact finite-dimensional
  representations cannot work for `SL_4(Z)`, by Magee and de la Salle, arXiv:2312.03220. What would revive it: a nonsofic group whose quotient by the amenable radical has an MF reduced C*-algebra.

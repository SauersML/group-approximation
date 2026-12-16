---
rg: 2
id: finitely-presented-sofic-mf-group-without-traces
kind: claim
title: A finitely presented sofic group is MF in the weak sense but not MF with traces
distinct_from:
  sofic-weak-mf-group-that-is-not-mf-with-traces: that group is a wreath product with integer lamps, finitely generated and not finitely presented, and its MF property is proved directly; this one is finitely presented and uses Shulman's amalgam theorem.
  finitely-presented-sofic-non-mf: that group is not MF even in the weak sense.
---

Let `Gamma = Z^3 x| SL_3(Z)` and

`P = < Gamma, t, s | t (v,A) t^-1 = (2v,A) and s (v,A) = (v,A) s for all (v,A) in Gamma >`.

Then `P` is finitely presented, sofic, and MF in the weak sense, and it is not MF with traces (defined in
`fc-central-quotients-of-rf-groups-are-mf-with-traces`). For `e` in `Z^3` not divisible by `2`, the element `w = [e, t s t^-1]` is not `1`, and its normalized trace tends to `1`
in every sequence of operator-norm asymptotic representations of `P`.

`P` is also the double `V *_Gamma V` of the ascending HNN extension `V = <Gamma, t>`, and the free wreath product of `Z` by `V` over `V/Gamma`.

**Trust.** The MF property uses Theorem 10 of Shulman, arXiv:2603.13564, a preprint, through `symmetric-double-weak-mf`. The other statements do not. Soficity uses
Theorem 3.7 of Gao, Kunnawalkam Elayavalli and Patchell, arXiv:2401.04945.

**Credit.** Found by an AI referee (`ga-cite-rings-referee-b`) of `sofic-hyperlinear-mf-and-mf-with-traces-have-eight-regions`, as the answer to a question left open in the draft.

DERIVATION
finitely-presented-sofic-mf-group-without-traces-proof

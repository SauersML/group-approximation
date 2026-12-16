---
rg: 2
id: amenable-edge-graphs-of-rf-groups-are-mf-with-traces
kind: claim
title: A graph of groups with residually finite or amenable vertex groups and amenable edge groups has a fundamental group that is MF with traces
distinct_from:
  mf-with-traces-closed-under-low-dimensional-amalgams: that allows every vertex group that is MF with traces and restricts the edge groups; here the vertex groups are restricted and every amenable edge group is allowed.
  amenable-amalgams-are-regular-mf: that has amenable factors and gives an MF algebra with a regular trace; here the matrix models have the traces, and residually finite vertex groups are allowed too.
  finitely-presented-sofic-mf-group-without-traces: that is a double of a residually finite group over a subgroup with property (T) that is not MF with traces; it shows that some condition on the edge groups is needed.
---

*MF with traces* is defined in `fc-central-quotients-of-rf-groups-are-mf-with-traces`.

**Theorem.** Let `G` be the fundamental group of a countable graph of countable groups. Suppose that every vertex group is residually finite or amenable, and every edge group is amenable. Then `G` is MF with traces.

In particular `G_1 *_A G_2` is MF with traces if `G_1` and `G_2` are countable and residually finite and `A` is any common amenable subgroup. The group `A` may have torsion and need not be closed in the profinite topology of `G_1` or `G_2`. The amalgam itself need not be residually finite.

**The edge groups matter.** The double `V *_Gamma V` in `finitely-presented-sofic-mf-group-without-traces` is not MF with traces, although `V` is residually finite. There `Gamma` has property (T).

**More vertex groups.** The proof gives more, still for amenable edge groups. It is enough that every vertex group `G_v` has a homomorphism to the unitary group of the norm ultrapower `Q_w` of the universal UHF algebra that has the regular trace and is *exact* on the edge groups at `v`: on `K_0(C*(A))` it is the canonical trace. So a vertex group may be any
group that is MF with traces if all its edge groups are in the class `𝒜` of `mf-with-traces-closed-under-low-dimensional-amalgams`.

**What was known.** All these groups are sofic, because residually finite and amenable groups are, and graphs of groups with amenable edge groups preserve soficity (Elek and Szabó, and Păunescu, for amalgams; Ciobanu, Holt and Rees, arXiv:1212.2739, Theorem 1.2, for graphs of groups). For amalgams of amenable groups, Schafhauser (arXiv:2306.02498, Theorem 1.3) has the
stronger conclusion with the norms of the reduced C*-algebra when the edge group is normal, and Shulman (arXiv:2603.13564) has a theorem on the full C*-algebra. Gao, Kunnawalkam Elayavalli, Manzoor and Patchell (arXiv:2603.24502, Corollary 1.2) treat doubles over separable subgroups, with reduced norms. We found no source for the statement above in web searches on
2026-12-15 and 2026-12-16.

DERIVATION
graphs-of-groups-with-exact-models-on-edges-proof

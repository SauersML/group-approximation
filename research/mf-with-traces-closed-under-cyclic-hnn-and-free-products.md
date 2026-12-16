---
rg: 2
id: mf-with-traces-closed-under-cyclic-hnn-and-free-products
kind: claim
title: MF with traces is closed under free products, and under amalgams and HNN extensions over infinite cyclic subgroups
distinct_from:
  hnn-over-infinite-cyclic-subgroups-preserves-mf: that starts from the same hypothesis and gives an MF C*-algebra that contains the HNN extension and carries a trace that is regular on the group; here the matrix models themselves have regular traces, so the construction can be repeated.
  regular-mf-central-hnn-closure: that treats stable letters that centralize any subgroup, with a regular trace on some MF algebra; for MF with traces that statement is false.
  fc-central-quotients-of-rf-groups-are-mf-with-traces: that gives examples of groups that are MF with traces; this gives closure properties of the class.
---

*MF with traces* is defined in `fc-central-quotients-of-rf-groups-are-mf-with-traces`. For countable groups it is the same as *matricially regular* in
`hnn-over-infinite-cyclic-subgroups-preserves-mf`.

**Theorem.** Let `G`, `G_1`, `G_2` be countable groups that are MF with traces.

1. The free product `G_1 * G_2` is MF with traces.
2. If `a, b` in `G` have infinite order, then `< G, t | t a t^-1 = b >` is MF with traces.
3. If `a_1` in `G_1` and `a_2` in `G_2` have infinite order, then the amalgam `< G_1 * G_2 | a_1 = a_2 >` is MF with traces.

The class is also closed under subgroups, finite direct products and unions of countable increasing chains.

**The edge group matters.** The double `V *_Gamma V` in `finitely-presented-sofic-mf-group-without-traces` is not MF with traces, although `V` is residually finite, hence MF with traces. There the edge group `Gamma` has
property (T).

**A warning on names.** Some nodes call a group *regularly operator-MF realized* if it embeds in the unitary group of an MF C*-algebra that has some tracial state which is regular on the group (`regular-mf-central-hnn-closure`). This is weaker than MF with traces: that state need not be a
limit of matrix traces. The double `V *_Gamma V` has the weaker property, by `regular-mf-symmetric-doubles-are-regular-mf`, which uses Shulman's preprint arXiv:2603.13564, and not the stronger one.

## Attempts

- **Amenable edge groups (2026-12-15): done for many torsion-free edge groups, open in general.** See `mf-with-traces-closed-under-low-dimensional-amalgams`, which also says where the argument stops, for example at `Z^4`.

DERIVATION
mf-with-traces-cyclic-hnn-proof

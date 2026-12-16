---
rg: 2
id: free-minimal-z2-action-with-fp-derived-full-group
kind: claim
title: "Some free minimal action of Z^2 on a Cantor set has a finitely presented amenable topological full group with finitely presented simple commutator subgroup"
distinct_from:
  free-minimal-zn-derived-full-groups-are-never-fp: "that is the opposite answer to Matui's question; this refutes it"
  fp-simple-amenable-polygon-exchange-groups: "that is the cited theorem about exchanges of m separate squares; this glues the squares into one free minimal Z^2-action"
  labbe-shift-derived-full-group-is-finitely-presented: "that asks about one named shift and stays open"
---

**ESTABLISHED, given the OpenAI preprint** cited in `fp-simple-amenable-polygon-exchange-groups`. The step from that preprint to `Z^2`-actions is proved here and is short. We make no claim of priority.

**What is theirs and what is added.** The preprint already has a free minimal action of `(O/Z)^2`, which is isomorphic to `Z^2`, on the Cantor set `X`. Its finitely presented group consists of the piecewise translations of `m` copies of `X`, with `m` large; for `m = 1`, which is the full group of the action itself, it does not claim finite presentation. It does not mention the question of Matui or the AIM problem. Added here is only that the `m` copies can be glued to *one* free minimal action of `Z^2` (about ten lines).

**Theorem.** For every large enough integer `m` there is a free minimal action of `Z^2` on a Cantor set `Y_m` such that
- the topological full group `[[Z^2 ~ Y_m]]` is amenable and finitely presented;
- its commutator subgroup is infinite, simple, amenable and finitely presented.

**The action.** Cut the plane along all lines `x = t`, `y = t`, `y - lambda x = t`, `x - lambda y = t` with `t` in `O = Z[tau]`, and divide by the lattice spanned by
`(m, tau)` and `(0,1)`. The group `O^2` acts by translations. The lattice acts trivially, and the quotient of `O^2` by it is `Z^2`.

**What it decides.**
- **Matui's question** (arXiv:1602.00383v2): "We do not know if D([[G_φ]]) can be finitely presented when φ is a free minimal action of Z^N." For `N = 2` it can. So
  `free-minimal-zn-derived-full-groups-are-never-fp` is false.
- **Problem 2.5 of the AIM list *Amenability of discrete groups*** (http://aimpl.org/amenablediscrete): "Find an example of a Z²-action on a Cantor set such that the commutator subgroup of the topological full group
  is f.p." As printed, the problem does not ask for a free or minimal action; this example is both.

**A consequence inside this graph.** By `free-minimal-zn-fp-derived-full-groups-live-only-on-sfts` the action on `Y_m` is conjugate to a free minimal subshift of finite type. By
`zd-derived-full-group-fp-forces-quantum-rigidity` that subshift is quantum rigid at all large scales over every field of characteristic other than 3 and 5. The first of these two results has not been
reviewed independently.

**What stays open.** Labbé's shift and the Penrose tilings (`labbe-shift-derived-full-group-is-finitely-presented`, `penrose-derived-full-group-is-finitely-presented`). Free minimal actions of `Z^N` for
`N >= 3` are not treated here.

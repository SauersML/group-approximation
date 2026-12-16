---
rg: 2
id: amenable-groups-in-fg-simple-amenable-groups
kind: claim
root: true
title: Every countable amenable group embeds in a finitely generated simple amenable group
distinct_from:
  amenable-groups-embed-in-simple-kazhdan-linear-sofic: that gives a simple linear sofic host, which is not amenable; here the host has to be amenable.
  fp-infinite-simple-amenable-group: that is about one finitely presented example; here every amenable group has to fit into some host, and the hosts need only be finitely generated.
---

**OPEN.** Is every countable amenable group a subgroup of a finitely generated simple amenable group?

**Where it is asked.** S. Kionke and E. Schesler, *From telescopes to frames and simple groups*,
[arXiv:2304.09307](https://arxiv.org/abs/2304.09307), Introduction: "it is natural to ask which groups embed into
finitely generated, simple amenable groups. As far as we know, a complete answer to that question seems yet to be out
of reach."

**What is known.**

- *Without finite generation the answer is yes.* R. Grigorchuk, R. Kravchenko and A. Olshanskii, *Constructions of torsion-free countable, amenable, weakly mixing groups*, [arXiv:1405.7605](https://arxiv.org/abs/1405.7605), Theorem 3.4: every countable amenable group embeds in a countable simple amenable group. The simple group can keep any combination of these properties: torsion-free, right orderable, orderable, elementary amenable, and others in their list.

- *Without simplicity the answer is yes.* A. Olshanskii and D. Osin, *A quasi-isometric embedding theorem for groups*, [arXiv:1202.6437](https://arxiv.org/abs/1202.6437), Corollary 1.3: every countable amenable group embeds in a finitely generated amenable group.

- *For finitely generated residually finite amenable groups the answer is yes:* Kionke and Schesler, Theorem 1.2. Their simple groups are locally embeddable into finite groups (LEF).

- *What cannot survive.* A finitely generated infinite simple amenable group is never elementary amenable (`fg-infinite-simple-groups-are-not-elementary-amenable`) and never left-orderable (`amenable-fg-simple-groups-are-not-left-orderable`). So the list of Grigorchuk, Kravchenko and Olshanskii does not carry over. Whether such a group can be torsion-free is their Question 1.2.

- *LEF hosts are not enough.* LEF passes to subgroups. A finitely presented amenable group that is not residually finite is not LEF, so it needs a host that is not LEF. The finitely presented simple amenable group of `fp-infinite-simple-amenable-group` is not LEF.

**Smallest test cases.** Two finitely presented elementary amenable groups that are not residually finite, hence not LEF.
We do not know a finitely generated simple amenable group that contains either of them.

- *Houghton's group `H_3`.* It acts on three rays, by translations near the ends. It contains the infinite simple group of even permutations with finite support. (Finitely presented by K. Brown, 1987; not LEF, see [arXiv:1310.4736](https://arxiv.org/abs/1310.4736).)

- *Abels' quotient `Γ_p`,* matrices over `Z[1/p]` modulo a central copy of `Z` (`abels-prufer-quotient-is-fp-sofic-with-fd-invisible-center`). It is solvable, and its centre contains the group of all roots of unity of `p`-power order. It acts on a Cantor space with one singular point (`abels-quotient-product-form-model-with-one-singular-point`), and no skew product with locally constant cocycles over a compact base can carry its centre (`compact-skew-products-cannot-carry-divisible-fiber-subgroups`).

**Searches.** On 2026-12-16 we searched this graph, the web, arXiv and Zenodo and found no answer.

**A reformulation.** *A nontrivial countable group `G` embeds in a finitely generated simple amenable group iff it
embeds in a finitely generated amenable group `E` such that every nontrivial element of `G` normally generates `E`.*

Proof. A simple group `E` has the property. Conversely, let `E` be as described. As `E` is finitely generated and
nontrivial, it has a maximal proper normal subgroup `M` (Zorn). If `M` contained some `g ≠ 1` of `G`, it would contain
the normal closure of `g`, which is `E`. So `M ∩ G = 1`, and `G` embeds in `E/M`. This group is finitely generated,
simple and amenable. ∎

So by the theorem of Grigorchuk, Kravchenko and Olshanskii it is enough to embed every countable simple amenable group
`K` in a finitely generated amenable group `E` that is the normal closure of `K`.

## Attempts

**1. Wreath products (2026-12-16).** The embeddings of Hall, Neumann and Neumann, and Olshanskii and Osin put `K` into
the base of a wreath product `K ≀ T` or of a subgroup of an unrestricted one. *Where it breaks:* the base is normal,
so the normal closure of `K` lies in it, and the group `T` is left as a quotient. Taking `T` perfect or simple does
not help. *What would revive it:* a construction in which base and top are exchanged by an element of the group.

**2. A Cantor space on which `G` moves pieces around (2026-12-16).** One would like `G` to act on a space by permuting
disjoint clopen pieces `U_g`, `g ∈ G`, by left translation, near one singular point. The full group of that action
alone is amenable: it is an extension of a direct limit of finite groups by `G`. *Where it breaks:* a finitely
generated amenable group `E` that acts minimally on a compact space has an invariant probability measure, and by
minimality every nonempty open set has positive measure. So there is no infinite family of disjoint nonempty open sets
that `E` permutes transitively. For residually finite `G` one can use finite orbits of pieces, and this is the case of
Kionke and Schesler. *What would revive it:* a faithful measure-preserving action of `G` on a Cantor space, with full
support, whose topological full group is amenable. For a group that is not LEF we know no such action except inside
groups that are already simple.

**3. Infinite products of commuting copies (2026-12-16).** Let `K` be countable simple amenable, let `B` be a finite
perfect group with homomorphisms `φ_i : B → K` whose images have disjoint supports `U_i` that shrink to one point `p`,
and let `E` be generated by a finitely generated subgroup of `K` and by the products `b̃ = φ_1(b)φ_2(b)…`. If the
stabilizer of `p` in `K` commutes with `φ_i(B)` for large `i`, then every element of `E` is an element of `K` times
finitely many conjugates of tails of such products, and `E` is a limit of subgroups of `K` in the space of marked
groups. *Where it breaks:* a limit of amenable groups need not be amenable. Amenability of `E` would follow if the
action of `E` on the orbit of `p` were extensively amenable (Juschenko, Matte Bon, Monod and de la Salle). For finite
pieces the orbit graph is recurrent, and this gives it. If the orbits of the finitely generated part are infinite and
transient, we have no argument. *What would revive it:* a proof of extensive amenability for orbit graphs that are
glued from transient amenable pieces along single points.

**4. `G` acting by translation on a set, with its ends moved by other elements (2026-12-16).** *Where it breaks:* `G`
fixes the ends of its own orbits. So the action of `E` on the set of these ends is a quotient of `E` in which `G` is
trivial, and `G` does not normally generate `E`. *What would revive it:* an action in which `G` also moves the ends,
which means a faithful action of `G` on a second space of the kind asked for in attempt 2.

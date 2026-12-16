---
rg: 2
id: amenable-self-similar-rn-groups-are-sofic
kind: claim
title: The Röver–Nekrashevych group of every countable amenable self-similar group is sofic
distinct_from:
  expanding-matrix-rn-groups-are-sofic: that is the case G = Z^r acting through an expanding integer matrix; this allows every countable amenable self-similar group, with a different way of moving frames.
  subexponential-activity-rn-groups-are-sofic: that assumes a bound on the activity of the elements and no amenability; this assumes amenability and no bound on the activity. Neither proof uses the other theorem.
  amenable-orbit-full-group-subgroups-are-sofic: that needs an invariant probability measure on the space; the groups here have none on Cantor space.
  self-similar-kazhdan-full-groups-not-hyperlinear: that needs property (T) for the full group; a group V_d(G) never has property (T), because its subgroups with property (T) are residually finite (`kazhdan-subgroups-of-rover-nekrashevych-groups-are-rf`) and it contains the infinite simple group [V_d,V_d].
---

**Setting.** Let `X` be a finite set with `d >= 2` elements, `X*` the set of finite words and `X^omega` the Cantor space of infinite words. A group
`G` of automorphisms of the rooted tree `X*` is *self-similar* if for all `k` in `G` and `w` in `X*` the section `k|_w`, defined by `k(wu) = k(w) k|_w(u)`, is in
`G`. Its Röver–Nekrashevych group `V_d(G)` is the group of all homeomorphisms `g` of `X^omega` for which there is an `m` such that for each `p` in `X^m`

```text
g(pu) = p' k(u)   for all u in X^omega,   with p' in X* and k in G depending on p.
```

**Theorem.** If `G` is countable, amenable and self-similar, then `V_d(G)` is sofic.

No assumption is made on activity, contraction, recurrence, finite generation or finiteness of states.

**Special cases.** `G = 1` gives the Higman–Thompson groups `V_d`, first proved sofic by Chaudkhari, Juschenko and Muliarchyk (arXiv:2610.25415). For finite `G` the theorem also follows from
their result, since `V_d(G)` then embeds in Thompson's group `V` (Bodart, D'Angeli, Perego and Rodaro, arXiv:2608.02111, Proposition 3.4). `G = Z^r` with an expanding integer matrix
gives `expanding-matrix-rn-groups-are-sofic`. The theorem also covers, for example, every faithful self-similar action of a countable solvable group.

**What is new in the proof.** As in the case of `Z^r`, whatever is attached to a cell of the random pointer structure is moved piece by piece when a group element cuts the cell. For `Z^r` one
finite torus records both where an object is in the cell and how the cell is oriented. For general `G` the two are separated. The place of an object is a word of a fixed length `M` behind the address of its cell; `V_d(G)` acts partially on
the pairs (address, place), for every self-similar group `G`. The orientation is an element of a finite symmetric group; it is expressed relative to an element of `G` that is read off from the places
of the *tokens* in the cell by an approximately equivariant map. Such maps exist because `G` is amenable, and this is the only place where amenability is used.

**Where it stops.** If `G` is not amenable, then for some finite subset of `G` and some error bound no such map exists, however many tokens there are: the image of the uniform measure would be an almost
invariant probability measure on `G`. So nothing is said here about, for example, self-similar free groups or groups such as `SL_n(Z)`, `n >= 2`. Amenability of the groupoid of germs does not make a full
group sofic in general: Brin's `nV` is the full group of an amenable groupoid, a product of `n` groupoids of shifts of finite type (H. Matui, arXiv:1512.01724), and it is not sofic for large `n` (arXiv:2610.09524, Theorem 1.4, a preprint). This does not decide the case of `V_d(G)` with `G` not amenable and an amenable groupoid of germs.

Literature checked 2026-12-15 (web search, excerpts only): no statement on soficity of `V_d(G)` for an infinite group `G`
was found.

---
rg: 2
id: normal-kazhdan-subgroups-make-loops-cheap
kind: claim
title: "If a finitely presented group P has a finitely generated normal subgroup N with property (T) and free quotient P/N, then adding a letter that commutes with N raises the price of loops in finite permutations by at most C n, but raises the Dehn function to at least the distortion of N in P; if P is hyperbolic, N infinite and P/N not trivial, the price is linear and the Dehn function at least exponential"
distinct_from:
  finite-models-fill-loops-below-the-dehn-function: "That is the case P = N, where the new group is a direct product and the gap is between linear and quadratic."
  finite-models-can-fill-exponential-loops-linearly: "That is about one sequence of words, in one residually finite group. This bounds the price of all trivial words by the price in P."
  linear-forcing-constant-and-exponential-area: "That asks for a residually finite example. This reduces it to a residually finite hyperbolic group P of the kind described here."
  belegradek-osin-rips-construction: "That constructs groups P. This is about finite models of a group built from P."
---

For a finite presentation of a group `G` let `A_G(n)` be the price function: the largest forcing constant `A_R(w)` over the words `w` of length at most `n` that are trivial in `G` (`forcing-constant-is-area-in-dimension-two`). Up to constants and a linear term it does not depend on the presentation (`classical-groups-pay-full-price-for-loops`).

**Setting.** `P` is a finitely presented group and `N` a finitely generated normal subgroup of `P` with property (T), such that `P/N` is free of finite rank `r >= 0`. Let

`G = <P, t | t commutes with N>`.

`G` is finitely presented, since `N` is finitely generated. For `r = 0` it is `N x Z`.

**Theorem.**

1. Take any finite presentation of `P`, and present `G` by adding the letter `t` and the relators `[t,s]`, where `s` runs over words for a finite generating set `S` of `N`. For these presentations there is `C` with `A_G(n) <= C n + A_P(n)` for all `n`.
2. Let `S` be the generating set of `N` in 1. If `u` is a word for an element of `N` in the generators of `P`, then the area of `[t,u]` is at least the word length `|u|_S` of this element in `N`. So the value of the Dehn function of `G` at `2n + 2` is at least the distortion of `N` in `P` at `n`.
3. If `P` is hyperbolic, `N` is infinite and `r >= 1`, then `A_G(n) <= C n`, and the Dehn function of `G` is at least `2^(cn)` for some `c > 0` and all large `n`.
4. `G` is residually finite if and only if `P` is.

**Groups as in 3 exist.** Belegradek and Osin (`belegradek-osin-rips-construction`): for every non-elementary hyperbolic group `H` there is a hyperbolic group `P` with a normal subgroup `N` that is a quotient of `H`, and `P/N = Z`. Here `N` is infinite, since `Z` embeds in `Out(N)` (Theorem 1.1 (e) of their paper, https://arxiv.org/abs/math/0605553). If `H` has property (T), so has `N`.

**What this does not give.** It is not yet the example asked for in `linear-forcing-constant-and-exponential-area`. We do not know whether the groups `P` of Belegradek and Osin can be residually finite, or whether finite models see `N` at all. If they do not see it, that is, if the letters in `S` have finite forcing constants themselves, then a linear price is no surprise. By 3 and 4 a yes to the following question would be enough: *is there a residually finite hyperbolic group with an infinite, finitely generated normal subgroup `N` with property (T) and quotient `Z`?* This is `rf-hyperbolic-kazhdan-by-cyclic-group-exists`. The best known source of residually finite hyperbolic groups does not help: a hyperbolic group that acts properly and cocompactly on a CAT(0) cube complex has the Haagerup property, so it has no infinite subgroup with property (T).

**Meaning.** The group pays for the distance inside `N`, because the letter `t` has to be moved past each letter of `N`. Finite models only pay for the path in `P`: along the path the almost commuting map is conjugated and repaired, and because `P/N` is free, the path returns through the same maps.

## Attempts

**Trees in place of lines.** One might try to replace "`P/N` is free" by an action of `P` on a tree whose vertex groups have property (T) and are commensurable, for example an irreducible cocompact lattice in the product of `Sp(2,1)` and a `p`-adic group of rank one. Two things go wrong.
- After several letters `t` the map in the proof is a product of conjugates of `t` that belong to different vertices. It almost commutes only with the intersection of their stabilizers. The index of this intersection is not bounded, so there is no uniform repair constant. Repairing the factors one by one seems to give only `C n^2`.
- In the arithmetic example the vertex group is not distorted: it acts cocompactly on a convex subset of the product of the symmetric space and the tree. So there would be no exponential gap.

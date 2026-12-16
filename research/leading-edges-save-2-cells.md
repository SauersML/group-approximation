---
rg: 2
id: leading-edges-save-2-cells
kind: claim
title: "Pivots for 2-cells: if in an order on a locally indicable image every chosen relator has a leading edge, and no generator leads twice, then all chosen 2-cells can be saved at once; if all relators are chosen, the group is sofic"
distinct_from:
  broken-2-cells-at-least-second-l2-betti-number: that has the lower bound and the case of right-angled Artin groups; this gives a general upper bound, which contains that case.
  mapping-torus-presentations-have-sharp-tree-defect: mapping tori are a special case of this, with the exponent sum of t as order.
  one-relator-groups-sofic: one relator is the case of a single leading edge; the method is that of Poulin--Wrobel and Son, applied to many relators at once.
---

*Broken* 2-cells, *reroutings* and the *tree defect* `td(P)` are defined in `broken-2-cells-at-least-second-l2-betti-number`.

**Setting.** Let `P = <S | R>` be a finite presentation of `G`. Let `pi : G -> Q` be a homomorphism to a locally indicable group with a Conradian right order (such an order exists by a theorem of Brodskii). Choose a function `level` on `S` with
positive integers as values, and a linear order on `S`. The edge from `y` to `sy` is written `(y, s)`; `y` is its *foot*. Read a relator `r` as a closed path from `z`. It runs through edges `(gz, s)`, in one direction or the other. Every letter of `r` gives one *occurrence* `(g, s)`. If an edge is run through twice, it gives two occurrences. So a leading edge, as defined now, is run through exactly once.

**Definition.** An occurrence `(g_0, s)` in `r` is *leading* if every other occurrence `(g, s')` in `r` has one of these properties:
1. `level(s') < level(s)`;
2. `level(s') = level(s)` and `pi(g) > pi(g_0)`;
3. `level(s') = level(s)`, `g = g_0`, and `s'` comes before `s` in the linear order;
4. `r = w^m` is a proper power, the root read from the foot `g_0 z` is an element `w_0` of order exactly `m` in `G`, `s' = s`, and `g = w_0^k g_0` with `0 < k < m`, each `k` once.

**Theorem.** Let `R'` be a subset of `R` such that every `r` in `R'` has a leading occurrence, with generator `s(r)`, and `s(r)` is different for different `r`. Then `td(P) <= |R| - |R'|`.

**Consequences.**
1. If one can take `R' = R`, then `td(P) = 0`. So `G` is sofic, `b_2^(2)(G) = 0`, and `G` has cost `1 + b_1^(2)(G) - b_0^(2)(G)`.
2. Let the presentation complex be aspherical and `G` infinite. Then `|R'| <= |S| - 1`. If `|R'| = |S| - 1`, then `td(P) = b_2^(2)(G) = |R| - |S| + 1`, and `b_1^(2)(G) = 0`.

**Examples.**
- *Right-angled Artin groups.* All generators have level 1, and `pi` sends each to 1 in the integers. In the relator `[a, b]` the edges with lowest foot are one `a`-edge and one `b`-edge, with the same foot. For the relators of a spanning forest every vertex except the roots leads once.
- *Mapping tori* `t a_i t^(-1) = Phi(a_i)`. The `a_i` have level 2, `t` has level 1, and `pi` is the exponent sum of `t`. The `a_i`-edge below the 2-cell leads.
- *One relator, and reducible presentations.* Each new generator gets a new level. After the usual normalization the edges of the new generator in the new relator have different feet, by Howie's theorems, so the lowest one leads. This is the argument of Poulin--Wrobel and Son.

**What it means.** Let the presentation complex be aspherical, and `G` torsion-free with the Atiyah conjecture. Then `b_2^(2) = 0` says that the matrix of the boundary map can be brought to triangular form over a skew field. The theorem says: if the pivots can be read off from an order, then the picture
itself becomes a tree, up to a share of 2-cells that is as small as we like. The question `tree-defect-equals-second-l2-betti-in-dimension-two` asks if this can always be reached.

**What is known and what is added.** The method is due to A. Poulin and K. Wrobel (*Cost of one-relator groups*, arXiv:2606.23506v2, Section 3), and J. Son (arXiv:2610.02213v3) added the words. Added here: several relators at the same level, equal feet, and proper powers at any place.
We found no earlier source for this form (searches of 2026-12-16, not exhaustive).

**Status.** Proved in `leading-edges-save-2-cells-proof`.

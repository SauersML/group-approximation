---
rg: 2
id: fpbs-hyperbolic-3-manifold-groups-fixed-price-one
kind: claim
title: Fundamental groups of closed hyperbolic 3-manifolds have fixed price one
root: true
distinct_from:
  fpbs-fixed-price-universal: that is the universal goal for every countable group; this is the single class of closed hyperbolic 3-manifold groups, cocompact lattices in PSL(2,C), with its own consequence for Heegaard genus.
  fpbs-normal-subgroup-bounded-cost-fixed-price-one: that is a general statement about extensions by normal subgroups of bounded action cost; this is one class it would settle through virtual fibering, and which could be settled otherwise.
---

**OPEN.** For every closed hyperbolic 3-manifold `M`, every essentially free
p.m.p. action of `pi_1(M)` has cost one.

Infimal cost one is known for these groups: a fibered finite cover gives an
infinite normal surface subgroup of infinite index, so Gaboriau's finite-cost
normal subgroup theorem applies (Gaboriau lecture notes, Theorem 2.56,
[Gab02b, Th. 3.4]). Fixed price is the open part.

**Why it matters.** Abert--Nikolov, arXiv:math/0701361, Theorem 2, verbatim:
"Either the Rank vs Heegaard genus conjecture is false or the Fixed price
problem has a negative solution." Their abstract says the conjecture "on
hyperbolic 3-manifolds is incompatible with the 'Fixed Price problem'". This
claim is the 3-manifold case of that alternative.

## Attempts

* **Normal subgroup of bounded cost.**
  `fpbs-hyperbolic-3-manifold-fixed-price-via-normal-subgroup` derives this
  claim from `fpbs-normal-subgroup-bounded-cost-fixed-price-one`, using
  virtual fibering, the fixed price `2g-1` of surface groups, and
  finite-index transfer (`fpbs-fibered-3-manifold-cost-inputs`). **Where it
  dies:** the extension statement is false, even for free normal subgroups of finite
  rank (`openai-group-without-fixed-price-is-free-by-cyclic`, 17 December 2026).
  So a proof has to use more about the surface group than that it is finitely
  generated and has fixed price. Theorem A
  (`fpbs-quotient-split-actions-have-cost-one`) gives cost one only for
  actions with a free finite-cost factor of `Z`, and the Bernoulli shift has
  none (`fpbs-quotient-split-not-bernoulli-contained`).
* **Gaboriau's chain or commensurated criteria.** These need an infinite
  subgroup of fixed price one that some chain of infinite intersections
  carries to the whole group. **Where it dies:**
  - in a torsion-free hyperbolic group the infinite amenable subgroups are
    cyclic;
  - if `<g> ∩ gamma <g> gamma^-1` is infinite, then `gamma` lies in the maximal
    elementary subgroup of `g`, which is virtually cyclic;
  - so every chain stays inside that subgroup.
* **Khezeli's product horoballs.** `pi_1(M)` contains no direct product of two
  infinite groups, and the fibered cover's product-coordinate metric fails to
  be left-invariant because the monodromy has infinite conjugacy orbits
  (`fpbs-split-product-metric-needs-finite-conjugacy-orbits`).
* **Transport graphing using every return time.** Use `t` together with the
  fibre generators restricted to a small set `A`, applied at every return of
  the `t`-orbit to `A`, not only the first. This needs no `N`-invariant factor.
  `fpbs-twisted-level-graph-generates-cyclic-extension` proves that the graphing
  generates iff a random twisted return graph on the fibre group is connected.
  For the Bernoulli shift that graph is independent twisted level percolation.
  Route `fpbs-hyperbolic-3-manifold-fixed-price-via-twisted-levels` derives
  this claim from its connectivity. **Where it dies (2026-09-12):**
  `fpbs-twisted-level-percolation-disconnected-at-low-density` shows that
  independent twisted level percolation is almost surely disconnected at
  small density, for every torsion-free hyperbolic `N semidirect Z`. Relative
  hyperbolicity with respect to `<t>` charges `t`-excursions linearly, so the
  number of paths is exponential while each path costs `delta^(l/2)`. So the
  route is invalidated. Correlating open levels along `t`-orbits, with rows
  independent across fibre lines, does not rescue it either (next bullet).
* **Transport sets correlated along `t`-orbits (2026-09-12).** Route
  `fpbs-3-manifold-fixed-price-via-correlated-transport-sets` derives this
  claim from the open claim
  `fpbs-cross-line-correlated-transport-set-generates`. **Where it waits:**
  `fpbs-line-independent-twisted-levels-disconnected` reuses the path count
  and pays `delta` once per fibre line. So a twisted return graph whose rows
  are independent across fibre lines is almost surely disconnected at the
  same `delta_0`, whatever the dependence along each `t`-orbit. That rules
  out every co-induced action, and every Bernoulli set read off one coordinate
  line, such as Rokhlin bases and rotation or odometer codings of that line.
  A working set must correlate openness across fibre lines, and it cannot do
  so through a factor on which `N` acts trivially.
  `fpbs-finite-window-twisted-levels-disconnected` extends this to sets that
  read any finite window `W`, below the threshold `delta_0^|W^-1 W|`, and
  shows that small generating sets can be taken local. Clumped sets open
  exponentially many paths with one rare event. So the claim waits on a
  clump-level count, or on a construction with clumps much larger than
  `1/delta`.
* **Direct fixed-price-one criteria.** Slutsky, arXiv:2607.20273, gives
  Theorem 1.1 (`|F_n S F_n^(-1)| / |F_n|^2 -> 0`) and Corollary 1.4 (ball
  growth). Bevilacqua--Bowen, arXiv:2510.05459, give Theorem 8.1 (a
  limit-amenable, partially doubly recurrent imp action of normalized cost
  one) and Corollary 9.4 (the overlapping neighbourhoods property). Gaboriau's
  higher-rank theorem (lecture notes, Theorem 2.54) needs real rank at least
  two. Since `pi_1(M)` is exact, Theorem 8.1 needs only an amenable, partially
  doubly recurrent action with infinite, non-atomic, essentially free ergodic
  components. **Where it waits:** Section 6 of
  `research/artifacts/fpbs/docs/normal-subgroup-fixed-price.md` shows the
  following.
  - Balls in `H^3`, in `PSL(2,C)` and in word metrics fail Corollary 1.4,
    because growth has no polynomial factor.
  - The overlapping neighbourhoods property fails for word metrics on
    hyperbolic groups.
  - The actions on horospheres, on geodesics of `H^3` and on the horofunction
    space have a null conservative part, so none of them is partially doubly
    recurrent.
  No sequence for Theorem 1.1 and no other amenable action for Theorem 8.1 is
  known.

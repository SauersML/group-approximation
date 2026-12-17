---
rg: 2
id: self-similar-rn-groups-are-sofic
kind: claim
refuted_by:
  - gem-rover-nekrashevych-group-that-is-not-hyperlinear
title: The Röver–Nekrashevych group of every countable self-similar group of tree automorphisms is sofic
distinct_from:
  amenable-self-similar-rn-groups-are-sofic: that proves it for amenable groups; this is the question for all countable self-similar groups.
  subexponential-activity-rn-groups-are-sofic: that proves it under a bound on the activity; this has no such bound.
---

**REFUTED (2026-12-17)** by `gem-rover-nekrashevych-group-that-is-not-hyperlinear`: for the contracting group with three marked letters and nine letters, `V_d(G)` is finitely presented and not hyperlinear. The statement and the notes below are kept as history. What is still open is the question for single groups `G`, for example self-similar free groups.

**The question was:** Let `X` be a finite set with `d >= 2` elements and `G` a countable self-similar group of automorphisms of the tree `X*`. Is the group `V_d(G)` of homeomorphisms of `X^omega` that are given piecewise by `pu -> p' k(u)`, `k` in `G`, sofic?

**Known.** Yes if `G` is amenable (`amenable-self-similar-rn-groups-are-sofic`) and if all elements of `G` have subexponential activity (`subexponential-activity-rn-groups-are-sofic`). First open cases: self-similar free groups, for example the one of the Aleshin automaton,
and groups with property (T), for example `PSL_n(Z)` and `Z^n x| SL_n(Z)`, `n >= 3`. A negative answer cannot come from a copy of Brin's group `2V` (`brin-2v-maps-trivially-to-almost-tree-automorphisms`) or from a non-residually-finite subgroup with property (T)
(`kazhdan-subgroups-of-rover-nekrashevych-groups-are-rf`).

Notation: `k^(v)` acts as `k` on the cone of the word `v`. If `k` fixes all letters, then `k^(v)` is the product of the commuting elements `(k|_x)^(vx)`.

## Attempts

All of 2026-12-15, lane ga-positive. The arguments in this section are not reviewed.

- **Stopping at a finite frontier (four versions).** *Tried:* random pointer structures in which a cell stays whole when an element cuts it, with labels in `G` on the pointers, labels in finite quotients of `G`, a cut at a fixed depth, or rare marks. *Breaks:* `k` has to be stopped on a finite set of
  cells chosen in the same way for all states. When the active set of `k` is large, elements of `V_d` that preserve it act on it like a non-amenable group, and such a choice would give an invariant mean. *Revived by:* moving the contents of a cell piece by piece, which is how the amenable case was proved.
  Details: `notes/ga-positive/routes-beyond-subexponential-activity.md`.
- **The amenable proof without amenability.** *Tried:* the same proof for other `G`. *Breaks:* in Lemma 1 of that proof, at the theorem of Ornstein and Weiss. The proof needs maps `theta` from views of a cell to `G` with `theta(kP) = theta(P) k^(-1)` for most `P`; the image of the uniform measure would be an almost invariant
  probability measure on `G`. *Revived by:* a rule that gives the orientation of the children of a cell without naming an element of `G`.
- **Compact orientations.** *Tried:* orientations in the closure of `G` in `Aut(X*)`, where sections are defined exactly. *Breaks:* this gives measure preserving maps of a compact space and not permutations of a finite set. In the quotient of `G` acting on level `M` a section is known only on level `M - 1`,
  and a lift that is right for most elements exists for amenable `G` but not, for example, when `G` has property (T). *Revived by:* showing that the measured equivalence relation of these maps is sofic.
- **Words of all lengths as places.** *Tried:* places in a cell are all words of length at most `M` and not only those of length `M`. Then `G` acts exactly, and the cut `xw -> (x,w)` commutes exactly with `G` and is undefined only at the empty word. So the places need no amenability. *Breaks:* at the orientations. If the longest
  place of a token in a cell has length `h`, the view of the cell determines `k` only on level `h`, so the view of a child can only use words of length at most `h - 1`. Elements of `V_d` hang a cell below another one whose `h` is smaller, with probability about one half. *Revived by:* cells whose precision does not have to decrease along
  the tree; by the next item they cannot be independent.
- **Towards a negative answer: three cones.** *Tried:* find a contradiction from sizes of orbits.
  - *Lemma.* In a sofic approximation of `V_d` on finite sets, let `a_p(omega)` be real numbers for the nonempty words `p`, with `a_(p')(f omega) = a_p(omega)` for most `omega` whenever `f` in `V_d` maps `pu` to `p'u` for all `u`. Then it is impossible that for most `omega` `a_v > a_(vx)` for all letters `x`, for a nonempty word `v`.
    *Proof.* Let `x, y` be two letters and `q` a word such that the cones of `v` and `q` are disjoint and do not cover `X^omega`. Some `f` in `V_d` maps the pair `(v,q)` to `(vx,q)`, so `a_q < a_v` and `a_q < a_(vx)` have almost the same probability. The second implies the first, so almost never `a_(vx) <= a_q < a_v`. The same holds for `y`. So `a_q` is
    almost never between `a_(vx)` and `a_(vy)`, ends included. But `V_d` permutes the triple `(vx, vy, q)`, and one of three numbers always lies between the other two, so this has probability at least about 1/3.
  - *Consequence.* Let every letter have an orbit with at least two elements under `G`, and let `k -> k|_x` map the stabilizer of `x` onto `G`. There is no sofic approximation of `V_d(G)` in which, for most points, copies of `G` on finitely many disjoint cones act by a genuine action, the stabilizer of the point in the product of these copies is
    the product of the stabilizers `J_p` in the single copies, and `J_v` fixes all letters. Indeed `k` in `J_v` then has `k|_x` in `J_(vx)`, so the index of `J_v` is at least twice that of `J_(vx)`; take for `a_p` the logarithm of the index.
  - *Breaks:* a sofic approximation may glue the copies of `G` on disjoint cones. For `PSL_n(Z)` they could act through a common abelian quotient of deep congruence subgroups, and then the stabilizer is not a product. Also, almost actions of `G` need not be close to genuine ones. *Revived by:* one group `G` with property (T) for which gluing can be
    excluded: then `V_d(G)` is not sofic. In the other direction, every model for such a `G` has to use cells that are correlated.

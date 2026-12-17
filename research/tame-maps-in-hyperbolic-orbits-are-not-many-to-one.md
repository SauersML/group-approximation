---
rg: 2
id: tame-maps-in-hyperbolic-orbits-are-not-many-to-one
kind: claim
root: true
title: "Inside the orbits of a hyperbolic group a tame map cannot be many-to-one; so the orbit equivalences between two hyperbolic Kazhdan groups have a common bound"
distinct_from:
  kazhdan-groups-have-one-rate-for-orbit-equivalence: "That gives one function for all groups with property (T), with finite integrals but no common bound for them. This gives a common bound when the groups are hyperbolic, and a statement on fibres that needs no property (T)."
  kazhdan-cocycles-into-hyperbolic-groups-have-one-rate: "That bounds one cocycle at a time. This bounds both cocycles of one orbit equivalence."
---

**OPEN.** There is no written proof, only the outline under "Why it should be true", by the AI agent that wrote the statements; nobody else has read it. The theorems, the corollary and the remark on free groups below are therefore conjectures, stated as they would be proved.

**In one sentence.** If a map moves points only inside the orbits of a hyperbolic group and carries generators to short elements most of the time, then it cannot send many points to one, and how rarely it does so is bounded by its tameness alone.

## Statement

`Γ` and `Λ` are finitely generated groups with word lengths `|.|`; `S` is a finite symmetric generating set of `Γ`. `ρ` and `σ` are free actions of `Γ` and `Λ` on a probability space `(X, μ)`, measure preserving and with the same orbits. A *map inside the orbits* is a measurable `p: X -> X` with `p(x)` in the orbit of `x`. It has a cocycle `a` with values in `Λ`:

    p(ρ_g x) = σ_(a(g,x)) p(x).

A *tail* is a function `ψ` on the natural numbers that decreases to 0. We say that `v` has tail `ψ` if `μ(|v| > M) <= ψ(M)` for all `M`.

**Theorem 1.** *Let `Γ` be hyperbolic and not virtually cyclic. For every tail `ψ` there is a tail `ψ'`, which depends only on `Γ`, `Λ`, their generators and `ψ`, such that for all `ρ`, `σ`, `p` as above: if `a(s,.)` has tail `ψ` for every `s` in `S`, then*

    μ{ x : more than K points have the same image as x }  <=  ψ'(K)        for all K.

**Theorem 2.** *Let `Γ` and `Λ` be infinite hyperbolic groups with property (T). There is one unbounded nondecreasing `φ`, which depends only on the groups and their generators, such that any two orbit equivalent free ergodic actions of `Γ` and `Λ` have an orbit equivalence whose two cocycles both satisfy*

    ∫ φ(|.|) dμ  <=  1        for every generator.

**Corollary.** *Write an orbit equivalence `θ` as a random bijection `F: Γ -> Λ` with `F(e) = e`, where `θ(ρ_g x) = σ_(F(g)) θ(x)` and `x` is random. For `Γ`, `Λ` as in Theorem 2 there is one compact set of probability measures on the space of all bijections such that every pair of orbit equivalent actions has an orbit equivalence whose law is in this set.*

So a sequence of orbit equivalences, well chosen, cannot degenerate: in the limit one has a bijection again, not only an injection.

## Why it should be true (outline only)

Suppose a tame map sends very many points to one. Stand at one of these points, `x`, and look at the others. They are so many that most of them are far away, so they are seen in the boundary of `Γ`. In a hyperbolic space three points have a centre, and only few points are near it. So a typical `x` sees all the others in at most two directions. If one moves `x` by a group element `g`, a fixed share of the crowd moves along by a bounded distance, since the cocycle takes only few values most of the time. So the directions seen from `gx` and the directions seen from `x`, moved by `g`, have one in common. But a random set of at most two points of the boundary cannot be nearly invariant in this way: a suitable `g` pushes it towards any point one likes, and three such points are too many.

## Remarks

- Theorem 1 would include free groups. A free group has injective endomorphisms whose image has infinite index. Theorem 1 would say that these are not limits of orbit equivalences in tame coordinates. The author's note says that for free groups this also follows from Gaboriau's theorem on the cost.
- Theorem 1 is false for `Γ = Λ = Z`. Cut the orbits of an action into long intervals, of length `L` or `L+1`, and send each interval to its first point. The generator goes to 0 except at the ends of the intervals, where it goes to `L` or `L+1`. If one squeezes the first points together inside much longer blocks, all values are 0 or 1 except on a small set. So the tails are as good as one likes, and `L` points have the same image.
- Nothing would be known about the growth of `φ`; the argument is by contradiction.
- What is proved without a common bound: `kazhdan-groups-have-one-rate-for-orbit-equivalence`. For one cocycle at a time and a hyperbolic target there is a common bound: `kazhdan-cocycles-into-hyperbolic-groups-have-one-rate`.

## Attempts

- **Directions in the boundary** (16 December 2026). This is the outline above. *Not written out:* that a fixed share of the crowd moves along by a bounded distance with constants that depend on the tail only; that the at most two directions can be chosen measurably, also when the crowd is finite but large; and the passage to the limit that gives the common bound `ψ'`.
- **Idempotents, a measured form of the co-Hopf property** (16 December 2026, a sketch for torsion-free groups with property (T)). Compose tame random maps independently. Up to cohomology their laws should form a compact semigroup. If one law came from infinitely many points with one image, so would every law in the closed ideal it generates, and by Ellis this ideal contains an idempotent. An idempotent law should give a symmetric Markov kernel, hence two typical maps whose composition is close to the identity, so a typical map is onto up to a bounded distance; this is a contradiction. It imitates the fact that an injective endomorphism `e` with `e e = e` is the identity. *Where it stops:* the law is idempotent only up to cohomology, so there is no honest composition on the space itself; it is not checked that the semigroup is compact and stays inside the proper cocycles, nor that "onto up to a bounded distance" gives a finite covolume for a random map. *What would revive it:* to work with the maps induced on the boundary, where the ambiguity disappears.
- **Counting classes of cocycles: fails.** Iterating a limit cocycle gives infinitely many tame cocycles over one action. For homomorphisms the pigeonhole principle would finish the proof. But the classes of cocycles over one action are countable in number and need not be finite.

## Sources and search

We made no search for earlier sources of the two theorems.


- S. Adams, *Boundary amenability for word hyperbolic groups and an application to smooth dynamics of simple groups* (1994): the use of the boundary and of centres of triples for orbit relations.
- D. Gaboriau, *Coût des relations d'équivalence et des groupes* (2000): the cost.

---
rg: 2
id: spins-on-two-trees-beat-every-finite-world
kind: claim
title: On a product of two trees some nearest-neighbour rule for classical spins has an energy per site that no finite closed system comes near
distinct_from:
  f2xf2-lacks-kechris-property-md: that is the statement about actions which is used here; this turns it into one local rule, one number and a fixed gap, and carries it to closed four-dimensional spaces
  gaussian-left-right-action-finite-iff-ce: that says which Gaussian actions finite actions approximate; this is about the lowest energy of a rule with finitely many spin values
  some-quantum-rule-on-a-tree-beats-every-finite-world: that asks for the same gap on a single tree, where classical spins never have it
---

Let `G` be a finitely generated group with finite generating set `S = S^(-1)`, and `K` a finite set of spin values. A *nearest-neighbour rule* is a function
`h` that gives a real number to the spin at a site and the spins at its neighbours `s`, `s` in `S`. A *finite closed world* is a finite set `V` with
a right action of `G`; the neighbours of `v` are the points `vs`.

- For `x : V -> K` the energy per site is the average over `v` in `V` of `h(x(v), (x(vs))_s)`. Let `e_fin(h)` be the infimum over all `V` and `x`.
- Let `e(h)` be the minimum of the integral of `h`, read at the identity, over the translation-invariant probability measures on `K^G`.

Always `e(h) <= e_fin(h)`, because a pair `(V,x)` gives an invariant measure: pick `v` at random and read `g -> x(vg)`.

**Theorem.** Let `G = F_2 x F_2` with its usual generators and their inverses, whose Cayley graph is the product of two 4-regular trees. There are `K`, a
nearest-neighbour rule `h` and `delta > 0` with `e(h) <= e_fin(h) - delta`.

**Complements.**

1. The gap is stable: every rule `h'` with `|h' - h| <= delta/4` has a gap of at least `delta/2`.
2. Quantum finite worlds do no better for this `h`: let each site carry `C^K`, and let the rule act at `v` as the diagonal matrix with entries `h(x(v), (x(vs))_s)`, `x : V -> K`. Then every state on every `V` has energy per
   site at least `e_fin(h)`.
3. The same holds, for rules of finite range, for every finitely generated group that contains `F_2 x F_2`. A rule of finite range is a function `f` of the spins at a finite set `D` of sites; its energy at `v` is `f((x(vd))_(d in D))`. One example is `G = pi_1(M) x pi_1(M)`, `M` a closed surface of
   genus 2. Its finite closed worlds are the finite coverings of `M x M`, closed spaces of dimension four that are locally the product of two hyperbolic planes.

**In words.** "The energy per site is at least `e_fin(h)`" is a law in every finite closed world as defined above, and it is false in the infinite one. No bookkeeping
that moves energy between nearby sites proves the law, even up to an error `eps < delta`: such moves do not change the mean under an invariant measure, so a bound `e_fin(h) - eps` at every site
would give `e(h) >= e_fin(h) - eps`.

**What it is not.** The rule is not explicit; its existence comes from MIP* = RE through the failure of Connes' embedding problem. The step from there is short.
In amenable groups that are residually finite there is no such gap.

---
rg: 2
id: non-mf-via-mitosis
kind: route
title: "Dead in general. One letter doubles every element of a subgroup into two commuting copies, so an energy that adds over the copies is twice itself"
target: nonhyperlinear-property-t-free-explicit-mf-witness
requires:
  - mitosis-kills-fp-groups-without-finite-quotients
---

**This road is closed as a general principle.** The obstacle is a theorem: `mitoses-of-residually-amenable-groups-are-mf`.

**The idea.** In the mitosis of a group `G` a letter `d` turns every `g` in `G` into `g` times a commuting conjugate copy of `g`. For matrices there are quantities that add over independent copies, such as the square of the Hilbert-Schmidt norm on a Lie algebra. Conjugation doesn't change them, so such a quantity is twice itself. It is finite for every matrix size, so it is 0. In infinite dimension it may be infinite, and nothing follows. This copies once per step; it isn't the
argument with infinitely many copies moved by one move.

**How far it got.**
- For exact representations of finite dimension it works: the closure of the image of `G` has an abelian identity component (part 2 of the theorem).
- For near-representations: if `G` is finitely presented without finite quotients, then on each irreducible piece where the matrices of `G` are not near 1, their image in the adjoint group of some simple factor is dense (`norm-models-fill-simple-lie-groups`). There may be more than one factor. There the energy of the Lie algebra is not 0, and one would like to double it.

**Where it dies.** The two copies of `G` nearly commute only on finitely many group elements. The Lie algebra belongs to the closure, that is, to arbitrarily long words, and there nothing is left of "nearly". So the energy need not double. This is not only a gap in the proof: for a finitely presented infinite simple amenable group the statement is false.

**What the obstacle teaches.** A relation that ties amenable subgroups together, in a graph of groups with amenable edge groups and amenable or residually finite vertex groups, can never exclude operator-norm models (`amenable-edge-graphs-of-rf-groups-are-mf-with-traces`). This excludes only laws that tie amenable subgroups together along such a graph of groups. It doesn't say that every law has to involve a nonamenable subgroup: each of the four relations of Higman's group binds only a copy of `BS(1,2)`, which is amenable, and whether that group is MF is open (`higman-four-cycle-intrinsic-mf-seed`).

**What is not closed.**
1. *Mitoses of finitely presented groups that are not residually amenable and have no finite quotients*, for example of Higman's group on five generators. First step: decide whether that group has a near-representation `a` for which `a ⊗ a` and `a ⊗ 1` are nearly conjugate. A yes, with `a` faithful in the limit, gives models of the mitosis on `C^n ⊗ C^n`.
2. *Mitosis applied again and again.* After `k` steps there are `2^k` commuting copies for about `2k` letters. Inside one finitely generated group this is the known argument with cheap copies, not a new one.

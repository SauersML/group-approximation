---
rg: 2
id: thompson-v-r5-coherent-carmichael-family
kind: claim
title: Compile arbitrarily large Carmichael families from the Bleak--Quick R5 presentation
refuted_by:
  - thompson-v-hyperlinear
artifacts:
  - research/artifacts/thompson-v-r5-coherent-alternating-packet-2026-08-21.md
distinct_from:
  thompson-v-r5-coherent-alternating-packet: that asks for an all-pairs approximate multiplication table for an entire leaf symmetric group; this asks only for conjugate order-three generators and their pairwise Carmichael relators.
  affine-clone-model-defeats-pure-thompson-prefix-error-spreading: that realizes context-local clone and finite leaf-permutation packets with private gauges; this claim requires all Carmichael generators to be literal matrix conjugates of one fixed Bleak--Quick generator in a single presentation model.
  gowers-hatami-finite-group-hs-stability: no finite-group exactification is used here; compact packing in the original matrix dimension is enough once the Carmichael family exists.
---

**REFUTED (2026-12-15)** by `thompson-v-hyperlinear`, which rests on the preprint arXiv:2610.25415. By `thompson-carmichael-collapse` the families would force `U(b)` to the identity in every model, and then `V` would not be hyperlinear. The statement and notes below are kept as history.

In the Bleak--Quick presentation let `b=(01 10 11)`.  Prove constants
`C,delta_0>0`, independent of family size and matrix dimension, such that the
following holds.

For every tuple `U in U(d)^X` with `def_R(U)<=delta_0` and every integer
`M>=2`, there are unitaries `W_1,...,W_M in U(d)` for which

```text
X_i=W_i U(b) W_i^*,
||X_i^3-I||_2 <= C def_R(U),
||(X_i X_j)^2-I||_2 <= C def_R(U)       for i!=j.        (CCF)
```

These are precisely the defining relator shapes in Carmichael's presentation

```text
A_(M+2)=<x_1,...,x_M | x_i^3=(x_i x_j)^2=1, i!=j>,
```

where the standard model is `x_i=(i,M+1,M+2)` (equivalently
`(1,2,i+2)` after relabelling).

The proposed Thompson construction chooses many common-pivot three-cycles on
clopen pieces.  Each is a group conjugate of `b`; the open quantitative step
is to choose the conjugating words so every pair relation in `(CCF)` is a
bounded-use consequence of the fixed R1--R5 relations, uniformly in `M`.
Only the Carmichael star is needed.  No consistent names for arbitrary
permutations and no multiplication table for `A_(M+2)` are required.

The exact group geometry is available.  Choose a finite maximal prefix code
`P={p_1,...,p_(M+2)}`.  The prefix replacements permuting the cylinders in
`P` give a copy of `S_(M+2)` in `V`, and

```text
x_i=(p_i p_(M+1) p_(M+2))
```

obey the Carmichael relations.  Each `x_i` is conjugate in `V` to `b` after
refining the source and target prefix partitions: both are one three-cycle on
clopen Cantor pieces with a nonempty clopen fixed complement.  What is not
automatic is a choice of finite-presentation words whose conjugacy and all
pair relations have uniformly bounded R1--R5 defect cost.

A concrete word-level formulation uses the local `S_4` packet in R1.  If `a`
is its transposition generator, then `b` and `b^a` are common-pivot
three-cycles and `(b b^a)^2=1`.  Seek words `g_i` such that every relative word
`g_i^(-1)g_j` admits, with bounded R1--R5 cost, a factorization through the
double coset

```text
C_V(b) a C_V(b^a).
```

The two centralizer factors should be certified by literal conjugates of the
R4/R5 disjoint-support commutators.  Then
`X_i=U(g_i)^*U(b)U(g_i)` are globally fixed names while every pair relation
reduces to the one R1 relation `(b b^a)^2`.  Constructing arbitrarily large
such certified cliques with a uniform word-defect budget is the remaining
group-theoretic target.

The strongest literal version of this paragraph is impossible by
`literal-one-cell-carmichael-cliques-are-uniformly-finite`: the edge words for
an unbounded family cannot each be freely equal to one conjugate from a fixed
finite template list.  A viable double-coset proof must therefore use a
bounded configuration of several relator cells whose long conjugating
boundaries cancel, or prove an averaged synchronization inequality.  Merely
choosing a pair-specific transporter and declaring its edge relation a
renamed R1/R5 cell does not close the global-name problem.

The affine-clone model remains a mandatory firewall: finite leaf permutation
packets can realize the Carmichael relator shapes locally.  Thus a proof must
use their simultaneous realization as literal conjugates of the one fixed
word `U(b)` in a model of the whole Bleak--Quick presentation, rather than
independent context gauges.

There is also no logical weakening merely from asking for the family instead
of the marked-word estimate.  By
`thompson-v-carmichael-compiler-is-linear-mark-collapse`, this claim is
equivalent to the linear bound

```text
||U(b)-I||_2 <= K def_R(U).
```

The forward implication is the existing compact-packing collapse.  For the
reverse implication take every `W_i=I`: the cube relator controls `B^3-I`,
and `B^4-I=B(B^3-I)+(B-I)` controls every Carmichael edge.  Thus a proposed
uniform synchronization proof must contain genuine marked-word collapse; the
unbounded-family language alone does not make the endpoint easier.

The tempting common-frame subroute is now closed negatively.
`finite-mark-centralizer-commutator-area-is-proper` proves that the individual
endpoint corrections in that reduction have filling area tending to infinity
as their centralizer cosets escape.  In particular,
`thompson-v-r5-uniform-common-pivot-centralizers` is refuted, even allowing
fillings to use every R1--R5 relator.  A surviving proof of `(CCF)` must cancel
several endpoint holonomies collectively, use an averaged synchronization
inequality, or avoid uniformly bounded individual centralizer commutators.

Simple cycle cancellation is not such a proof.
`collective-centralizer-cycles-are-free-gauge-identities` conjugates every
pair correction into a difference `Q_jQ_i^(-1)` of vertex gauges; their
product around a directed cycle freely reduces to the empty word.  This has
zero area but also no matrix content.  Collective cancellation can help only
if it retains a positive quantity such as a sum of squared edge defects.

An aggregate alternative now exists and does **not** supersede this target.
`subquadratic-carmichael-energy-collapse` collapses the same mark from the
merely subquadratic total squared edge energy `E_M=o(M^2)`, with no per-edge
bound at all, and `r5-subquadratic-carmichael-energy` is the corresponding
compiler target.  By `carmichael-energy-uniform-criteria-incomparable` the two
hypotheses are incomparable — `(CCF)` gives only `E_M=Theta(M^2)` at positive
defect, and a packet with a sublinear-density bad edge set satisfies the energy
criterion while violating `(CCF)` outright.  Neither target may be retired in
favour of the other.

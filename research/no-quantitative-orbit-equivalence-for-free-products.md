---
rg: 2
id: no-quantitative-orbit-equivalence-for-free-products
kind: claim
title: "Free groups and free products: actions with the same orbits, but no rate, however weak, for any orbit equivalence between them"
distinct_from:
  no-quantitative-ornstein-weiss-theorem: "That is about amenable groups, where all actions are orbit equivalent and the obstruction is built with blocks and tiles. This is about groups that are, up to finite index, nontrivial free products, so far from amenable; the proof is a different one and shorter."
---

**Status, 2026-12-16.** Proved in `no-quantitative-orbit-equivalence-for-free-products-proof`, from one theorem of D. Gaboriau. Statement and proof were written by an AI agent. A second AI agent, who wrote none of it, has read the proof and found it correct; its remarks are worked in. No human expert has checked it.

**In one sentence.** A free group has actions that share all their orbits, and still every orbit equivalence between them must move points farther along the orbits than any rate fixed in advance allows.

## Statement

All actions are free, ergodic, and preserve a probability measure on a standard space without atoms. `G` is a finitely generated group with word length `|.|`. Let `ρ` and `σ` be actions of `G`. An *orbit equivalence* from `ρ` to `σ` is an isomorphism `θ` of the spaces that maps the orbits of `ρ` onto the orbits of `σ`. It has two cocycles with values in `G`:

    θ(ρ_g x) = σ_(α(g,x)) θ(x),        θ^(-1)(σ_g y) = ρ_(β(g,y)) θ^(-1)(y).

For `φ: [0,∞) -> [0,∞)` the cocycle `α` is *`φ`-integrable* if for every `g` there is a `C` with `∫ φ(|α(g,x)|/C) dμ(x) < ∞`; the same for `β`.

**Theorem.** *Let `G` be a finitely generated group with a subgroup of finite index that is a free product `A * B` of two nontrivial groups, not both of order 2. There is an action `σ` of `G` with the following property. For every nondecreasing unbounded `φ` there are continuum many actions of `G`, all on the space of `σ` and all with the same orbits as `σ`, such that for no two of them there is an orbit equivalence with a `φ`-integrable cocycle. This holds for each of the two cocycles alone.*

It covers all nonabelian free groups of finite rank, all finitely generated virtually free groups that are not virtually cyclic (so `SL(2,Z)`), and free products such as `SL(3,Z) * SL(3,Z)`, whose factors are as rigid as groups can be.

## Why it is true

Let `G = A * B` with `A` infinite. Keep the action of `A`, and conjugate the action of `B` by a transformation `t` that moves every point inside its `A`-orbit. This gives a new action of `A * B`, and the orbits stay the same. The transformation `t` can move few points, but these very far. We must show that this damage cannot be repaired by another orbit equivalence. By a theorem of Gaboriau we can start with an action for which every orbit equivalence is of the form `x -> γ(x) x` with `γ(x)` in `G`. If `γ(x)` were large on much of the space, then the inverse elements `γ(x)^(-1)` would describe a finite measure near infinity of the group `A * B` that is almost invariant. This is impossible for the reason for which Hausdorff's and Banach and Tarski's paradoxes exist: `A` has two elements that move everything that begins with a letter of `B` to two disjoint places. So `γ` is small, and it cannot undo `t`.

## The question behind it

T. Delabie, J. Koivisto, F. Le Maître and R. Tessera ([arXiv:2002.00719](https://arxiv.org/abs/2002.00719), Question 1.5) ask for amenable groups whether one unbounded `φ` serves all pairs of actions. For amenable groups the answer is no (`no-quantitative-ornstein-weiss-theorem`). Outside the amenable groups orbit equivalence is no longer automatic, so the natural question is: does one `φ` serve all pairs of actions *that are orbit equivalent*? For some groups the answer is yes: orbit equivalent actions of the extended mapping class group of a closed surface of genus at least 3 are conjugate (Y. Kida, [arXiv:math/0607601](https://arxiv.org/abs/math/0607601), Theorem 1.4), so there bounded cocycles suffice. The theorem gives a large class of groups with the answer no, and there already a single action `σ` has no rate.

## What was known, and what is used

- D. Gaboriau, *Relative property (T) actions and trivial outer automorphism groups*, [arXiv:0804.0358](https://arxiv.org/abs/0804.0358), Theorem 1.8: every free product of countable groups as above has free ergodic actions whose orbit relation has a trivial outer automorphism group. This is the only deep fact used.
- Proposition 4.24 of arXiv:2002.00719: for each single orbit equivalence some unbounded `φ` works.
- L. Bowen, *Integrable orbit equivalence rigidity for free groups* ([arXiv:1601.00023](https://arxiv.org/abs/1601.00023)): which groups are orbit equivalent to free groups with integrable cocycles. There the group changes, and the rate is `φ(t) = t`.
- Searched on 16 December 2026: two web searches on quantitative orbit equivalence for groups that are not amenable. We found no earlier statement of this kind.

## What is not claimed

- Nothing is said about *every* action of `G`. For Bernoulli actions of free groups, for example, the question stays open here, since their orbit relations have many outer automorphisms.
- Free products with amalgamation over nontrivial groups, and surface groups, are not treated.

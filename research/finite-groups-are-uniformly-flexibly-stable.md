---
rg: 2
id: finite-groups-are-uniformly-flexibly-stable
kind: claim
title: Every uniform almost-action of a finite group on a finite set is uniformly close to an action on a slightly larger set, with constants that do not depend on the group (Becker and Chapman)
distinct_from:
  unitary-blr-average-self-corrects-uniformly: that is about unitary matrices and an average defect; this is about permutations and a uniform defect.
  thom-sl-and-sp-over-z-flexibly-p-stable: that is stability for fixed infinite groups with errors at fixed elements; this has errors uniform over a finite group and is used in the last step of that theorem.
---
For permutations `p, q` of a finite set let `d(p,q)` be the proportion of points where they differ.

**Statement.** Let `G` be a finite group, `X` a set with `n` elements, `f : G -> Sym(X)` any map, and `D = max over a, b of d(f(ab), f(a)f(b))`. Then there are a finite set `Y` containing `X` with `|Y| <= (1 + 546 D) n` and a homomorphism `h : G -> Sym(Y)` such that for every `g in G`

`|{x in X : h(g)x != f(g)x}| + |Y \ X| <= 1367 D |Y|`.

In particular, if `f(g)` is extended to `Y` by the identity, `d(h(g), f(g)) <= 1367 D` on `Y` for every `g`.

**Source.** This is Theorem 1.2 of O. Becker and M. Chapman, *Stability of approximate group actions: uniform and probabilistic*, J. Eur. Math. Soc. 25 (2023), 3599--3632, https://arxiv.org/abs/2005.06652, for finite groups. They prove it for all amenable groups, with the constants 1218 and 2039. The proof in `finite-groups-are-uniformly-flexibly-stable-proof` is theirs, with one definition widened (see its last section) and a slightly shorter count. No novelty is claimed.

**Why it is recorded.** It is the last step in the proof of `thom-sl-and-sp-over-z-flexibly-p-stable`, and it is also used there for the lifts of central subgroups. In all these places the group is finite.

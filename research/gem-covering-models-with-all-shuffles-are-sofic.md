---
rg: 2
id: gem-covering-models-with-all-shuffles-are-sofic
kind: claim
title: If the finite shuffles of a covering model generate a group that contains all even shuffles, then the model is already a sofic model
distinct_from:
  gem-weakly-sofic-by-cover-sofic-is-weakly-sofic: that defines covering models and uses them for extensions; this says which covering models give nothing beyond soficity.
  gem-weakly-sofic-is-sofic-with-submeasures: that compares covers by whole sets and by fractions of sets, up to a logarithm, in all finite models; this is the special case in which the group contains all even shuffles, and there the logarithm disappears.
  simple-group-relator-width-in-finite-simple-targets: that bounds relator width in symmetric and alternating groups for finitely presented simple nonsofic groups with arbitrary lengths; this is an elementary remark about one model at a time, for every group.
---

**A complete proof is below; nobody but its author has read it.** It is a wall for people who build models by hand. It is elementary, and we do not claim that it is new.

## Statement

Let `F` be a free group, `pi: F -> H` a homomorphism onto a group, `A` a finite set in `ker(pi)`, `B` a finite set in `F \ ker(pi)`, and `k >= 1`. Let `F` act on a finite set `Y` with at least 3 points, with image `T` in `Sym(Y)`. `Mov(w)` is the set of points moved by `w`, `Fix(w)` the rest.
Suppose that `Y` is not the union of `k` sets of the form `t Mov(a)`, `t Fix(b)` with `a in A`, `b in B`, `t in T`.

*If `T` contains `Alt(Y)`, then `|Mov(a)| < |Y|/k` for all `a in A` and `|Fix(b)| < |Y|/k` for all `b in B`.*

So if a group has, for all `A`, `B`, `k`, covering models with `Alt(Y) <= T`, then it is sofic. For a group that is not sofic, some `A, B, k` have only covering models in which `T` does not contain `Alt(Y)`.

## Proof

Let `S` be one of the sets `Mov(a)`, `Fix(b)`, let `n = |Y|` and `m = |S|`. If `m = 0` there is nothing to show. `Alt(Y)` acts transitively on the subsets of `Y` with `m` points: some permutation carries `S` to a given one, and if it is odd, multiply it by a transposition of two points of `S` or of two points outside `S`; one of the two exists since `n >= 3`.
Choose `r = ceil(n/m)` subsets with `m` points and union `Y`. They are `t_1 S, ..., t_r S` with `t_i in Alt(Y) <= T`. So `Y` is a union of `r` allowed sets, and a union of `r` sets is also one of `k` sets if `r <= k` (repeat one). Hence `r > k`, so `n/m > k`. []

## Use

- Bad sets with a large share can only be tolerated if the generated group is far from the group of all shuffles. The same proof works for every `T` that is transitive on the subsets of `Y` of the size of the bad set.
- It agrees with the reduction to matrices: for finitely generated simple groups only ranks over finite fields matter (`fg-simple-weakly-sofic-groups-are-finite-field-linear-sofic`).

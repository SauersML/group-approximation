---
rg: 2
id: nilradical-kourovka-10-8
kind: claim
title: Some Hausdorff topological group embeds in the multiplicative semigroup of no topological ring (Kourovka 10.8, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-10-8/),
[Lean theorem `K108.kourovka_10_8`](https://github.com/alunik/kourovka-lean/blob/7aadd605c7b65bc4c4adf8860caf630a09271a82/Kourovka/Problem108/Obstruction.lean#L15),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/docs/walkthroughs/10.8.md).
Their record credits V. I. Arnautov and A. V. Mikhalëv for the question and earlier embedding results, K.-H. Neeb for the group, and J. Dobrowolski, M. Kinyon and J. Urban for an earlier telescoping argument and its limits.

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and followed the proof sketch by hand (see "The idea"). Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

There is a Hausdorff topological group `G` such that no map `f` from `G` to a topological ring with `f(gh) = f(g)f(h)` is a homeomorphism onto its image. The ring need not have a unit, need not be associative and need not be Hausdorff.

This is the main Lean theorem. In the sketch, and as a lemma (`K108.obstruction`) in the Lean project: `G` has a central element `c ≠ 1` such that `f(c)` lies in every neighbourhood of `f(1)` for every continuous multiplicative `f` into a topological ring. So `f(c) = f(1)` if the ring is Hausdorff.

## The question

Kourovka Notebook 10.8, V. I. Arnautov and A. V. Mikhalëv, 1986: does there exist a topological group which cannot be embedded in the multiplicative semigroup of a topological ring? **Answer: yes.** The question is answered as printed.

## The idea

`G` consists of the maps "rotate by a unitary operator, then translate" on the Hilbert space `ℓ²`, with the central extension by `R` that measures areas (Heisenberg group). Unitary operators have the topology of pointwise convergence.

- Let `r_k` turn the `k`-th coordinate by a right angle. Then `r_k → 1` as `k → ∞`, because each fixed vector has small far coordinates. But `r_k` still moves the unit vector `e_k` a lot.
- Two short translations along `e_k` and `ie_k`, of length `(2n)^{-1/2}`, have the commutator `z` with height `1/n` in the centre. So `z^n` is a fixed central element `c`, while the translations tend to 1 as `n` grows, uniformly in `k`.
- In a ring one can add. With `P = f(r_k)` the difference `f(1) - f(c)` telescopes into three terms. Each contains a factor `f(1) - P` or `P - P²`, multiplied by sums that depend on `n` only. First choose `n` large, then `k` large: all three terms are small.

So the reason is a conflict between addition and two limits that are taken one after the other.

## What it means for us

- **More than asked:** one central element that every continuous multiplicative map into every topological ring sends next to `f(1)`.
- **Our pages:** none is touched. The neighbour is `big-groups-have-no-maps-to-hyperlinear-groups`: a large topological group has no non-trivial maps into groups of a certain kind.
- **Worth learning:** the ring only needs a jointly continuous product. This separates two kinds of linear representation. On the unit ball of the operators on a Hilbert space the product is jointly continuous for the strong topology, but the sums that occur here leave the unit ball.
- **Our remark:** the same telescoping sum, with Weyl operators on a Fock space, shows more for the full unitary group of an infinite-dimensional Hilbert space with the strong operator topology: every continuous multiplicative map into a Hausdorff topological ring is constant. The short proof is in [our review of this page](../research-reviews/nilradical-kourovka-10-8-citation.md). With the norm topology this is false, because there the group lies in the ring of bounded operators.
- **Next question:** none that we would take up.

---
rg: 2
id: bohr-dense-uniform-rigidity-of-weak-mixing
kind: claim
title: "Reported: every Bohr-dense set of integers contains a Bohr-dense set along which some infinite minimal weakly mixing system is uniformly rigid (Guo)"
---
**Source.** Contributed by Zhuowen Guo: *Uniform rigidity along Bohr-dense sets and weak scattering*, <https://hexagonmath.org/abs/2612.02943v1>, 16 December 2026, Theorem 1, Corollary 2 and Section 1.2.

**Status.** Reported, not refereed; the text calls itself a research draft. Hexagon marks the text "Primarily AI-generated text. Human understanding: some parts" and says that GPT-6.3 Astra generated it along a strategy given by the authors.

**What we checked** (16 December 2026). We read the statements and the introduction. We did not check the proof. There is therefore no route to this claim.

## Statement

A set `A` of integers is *Bohr dense* if for all `d ≥ 1`, all `β` in the torus `(R/Z)^d` and all integers `m` the distance of `aβ` from `mβ` becomes arbitrarily small for `a` in `A`. A homeomorphism `S` of a compact metric space `Y` is *uniformly rigid along* `R` if `S^r` tends to the identity uniformly as `|r|` tends to infinity in `R`.

**Theorem 1 (reported).** Every Bohr-dense set `A` of integers contains a Bohr-dense set `R` along which some infinite minimal system `(Y, S)` is uniformly rigid. The system is topologically weakly mixing, and every ergodic invariant probability measure on it is weakly mixing.

**Consequence 1.** If the theorem holds, there is a set `R` of positive integers along which every point of every minimal rotation has a dense orbit, while no point of `(Y, S)` has one. By the source, a set is Bohr dense exactly when every point of every minimal rotation of a compact abelian group has a dense orbit along it. Reason: take for `A` the positive integers. The set of all `S^r y` with `r` in `R` has only one possible limit point `y`, so its closure is countable, and an infinite minimal system has no isolated points.

**Consequence 2.** If the theorem holds, there is a Polish group with a dense cyclic subgroup that has no continuous homomorphism to the circle besides the trivial one and that acts continuously on a compact space without a fixed point. Reason: take the closure of the powers of `S` in the group of homeomorphisms of `Y`. It has no fixed point, because `Y` is infinite and minimal. If `χ` is a continuous homomorphism to `R/Z`, then `r χ(S)` tends to 0 along `R`. Without finitely many elements `R` is still Bohr dense, so `r χ(S)` also comes arbitrarily close to `χ(S)` for large `|r|` in `R`. Hence `χ(S) = 0`.

## What it answers, by the source

- Consequence 1 answers a question of Richter with no.
- Consequence 2 answers a question of E. Glasner. The source says that Farhangi had posted a Lean proof of a solution to Glasner's question before, by another construction; we have not seen it.
- Corollary 2 there: some weakly scattering system has a product with an infinite minimal weakly mixing system that is not transitive.

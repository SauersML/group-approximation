---
rg: 2
id: landers-difference-set-conjecture-is-false-citation
kind: route
title: "Import Gu's counterexample to Lander's conjecture (Lean proof, not run by us)"
target: landers-difference-set-conjecture-is-false
requires: []
---
Citation import, at statement level. This route is as reliable as its source: a formal proof that we have not run.

**Source.** `Lander.lander_counterexample`, `Lander.not_lander_conjecture` and `Lander.flss_question_6_8` in [`Lander.lean`](https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/blob/1977c045ed5d2dc966952e7d06405c4764608010/lander-conjecture/lean/Lander.lean), with the definitions in [`Lander/Statement.lean`](https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/blob/1977c045ed5d2dc966952e7d06405c4764608010/lander-conjecture/lean/Lander/Statement.lean), at commit `1977c045ed5d2dc966952e7d06405c4764608010`. By the README of the repository the proofs use only `propext`, `Classical.choice` and `Quot.sound`.

**From the Lean statement to the claim.**

- `G` is `Multiplicative (ZMod 9 × (Fin 3 → ZMod 8) × (Fin 5 → ZMod 2))`, that is `C_9 × C_8^3 × C_2^5`, of order `9 · 512 · 32 = 147456`.
- `IsDifferenceSet D 73536 36672` says that `D` has 73536 elements and that for every `g ≠ 1` exactly 36672 pairs `(x, y)` from `D` have `x * y⁻¹ = g`. `IsHadamardDifferenceSet D 192` adds that the group has `4 · 192^2` elements and that the two numbers are `2 · 192^2 - 192` and `192^2 - 192`.
- The theorem also says that 3 divides the order of `G` and `73536 - 36672 = 36864 = 192^2`, and that every Sylow 3-subgroup of `G` is cyclic.
- `LanderConjecture` speaks of all finite commutative groups, all difference sets with `λ < k` and all primes that divide both numbers, and says that no Sylow `p`-subgroup is cyclic. The second theorem is its negation. The weaker conjecture with the extra conditions `1 < k < v/2` and `λ > 0` is refuted too (`not_lander_conjecture_nontrivial`), so the counterexample is not a trivial one.

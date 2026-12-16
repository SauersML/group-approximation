---
rg: 2
id: universality-of-c-free-graphs-is-pi11-complete-citation
kind: route
title: "Import Gu's theorems on universal graphs with forbidden subgraphs (Lean proof, not run by us)"
target: universality-of-c-free-graphs-is-pi11-complete
requires: []
---
Citation import, at statement level. This route is as reliable as its source: a formal proof that we have not run.

**Source.** [`CFree/Theorem2.lean`](https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/blob/1977c045ed5d2dc966952e7d06405c4764608010/cfree-universality/lean/CFree/Theorem2.lean) at commit `1977c045ed5d2dc966952e7d06405c4764608010`, with the definitions in `CFree/Defs.lean` and `CFree/Theorem2/KleenePi11.lean`. By the README of the repository the proofs use only `propext`, `Classical.choice` and `Quot.sound`.

| Point | Lean statement |
|---|---|
| 1 | `strongUniversalIndex_pi11_complete` |
| 2 | `not_computable_strongUniversal` |
| 3 | `theorem2`, and `theorem2_uniform` for the computability of `C_D` from an index of `D` |
| 4 | no theorem of its own, see below; the paper has it in Theorem 1.2 |

**From the Lean statements to the claim.**

- `FinGraph` is a graph on the vertices `0, ..., n-1`, given by a symmetric table without loops. `AvoidsFin C G` says that no graph of `C` has an injective map to `G` that keeps edges. This is "`C`-free".
- `HasStrongUniversal C` asks for a countable `C`-free graph `U` such that every countable `C`-free graph has an embedding `G ↪g U`, which keeps edges and non-edges. In `HasWeakUniversal C` the map only keeps edges.
- `IsPi11 A` says that `A e` holds exactly when for all `f : ℕ → ℕ` a fixed formula holds at `e`. The formulas are built from `0`, `1`, `+`, `*`, the function `f`, `=`, `<`, the connectives and quantifiers over numbers.
- In 1 the reduction is by a computable function to lists of connected graphs with at least one edge.
- **Point 4.** `isPi11_iff_computableTree` says that every `Π^1_1` set `A` has a computable family of trees `T_n` such that `n` is in `A` exactly when `T_n` has no infinite branch. `theorem2_uniform` gives a computable function `f` such that `f n` has a strongly universal graph if `T_n` has no infinite branch, and no weakly universal one if it has. A strongly universal graph is weakly universal. So `n` is in `A` exactly when `f n` has a weakly universal graph. There are undecidable `Π^1_1` sets, for example the programs that do not halt.

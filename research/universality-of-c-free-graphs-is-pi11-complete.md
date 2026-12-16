---
rg: 2
id: universality-of-c-free-graphs-is-pi11-complete
kind: claim
title: "Whether the countable graphs without a given finite list of finite subgraphs have a member that contains every one of these graphs as an induced subgraph is Pi^1_1-complete, also for connected forbidden graphs; for containment as subgraphs it is Pi^1_1-hard (Gu, Lean proof)"
---
**Source.** Qiyuan Gu, *Universal graphs with forbidden subgraphs and the decision problem of Cherlin and Shelah*, [paper](https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/blob/1977c045ed5d2dc966952e7d06405c4764608010/cfree-universality/paper/cfree-universal.tex) in a public repository, version of 15 December 2026, Theorems 1.2 and 1.3. Lean: [`CFree/Theorem2.lean`](https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/blob/1977c045ed5d2dc966952e7d06405c4764608010/cfree-universality/lean/CFree/Theorem2.lean).

**Status.** Reported, with a Lean proof. Not refereed; we know of no run by a registry. The paper says that GPT-6.3 Astra found the proof under the substantial direction of the author, and that Claude Opus 5.5 wrote the text and the Lean files. The repository is named "Wikipedia Open Math Problem LLM Experiment".

**What we checked** (16 December 2026). We read the Lean file with the final theorems and their last steps, the definitions they use, and the introduction of the paper. A script found no `sorry` in the Lean files. We did not run Lean and did not check the proof.

## Statement

Graphs have no loops and no multiple edges. Let `C` be a finite list of finite graphs. A graph is *`C`-free* if no graph in `C` is isomorphic to a subgraph of it, induced or not. A countable `C`-free graph `U` is *strongly universal* if every countable `C`-free graph is isomorphic to an induced subgraph of `U`, and *weakly universal* if every countable `C`-free graph is isomorphic to a subgraph of `U`. "Countable" includes finite.

A set of natural numbers is `Π^1_1` if it is defined by one quantifier "for all functions from the natural numbers to themselves" in front of a formula of arithmetic. It is *`Π^1_1`-complete* if it is `Π^1_1` and every `Π^1_1` set can be reduced to it by a computable function.

1. The set of (codes of) lists `C` for which a strongly universal graph exists is `Π^1_1`-complete. Every `Π^1_1` set can be reduced to it by lists of connected graphs only.
2. No algorithm decides whether a finite list of finite connected graphs has a strongly universal graph.
3. From a computable tree `D` of finite sequences of natural numbers one can compute a finite list `C_D` of finite connected graphs such that: if `D` has no infinite branch, there is a strongly universal graph for `C_D`; if `D` has an infinite branch, there is not even a weakly universal one.
4. Every `Π^1_1` set can also be reduced to the question whether a weakly universal graph exists, by lists of connected graphs. So no algorithm decides this question either.

Point 4 follows from 3: a strongly universal graph is weakly universal, so a weakly universal graph for `C_D` exists exactly when `D` has no infinite branch.

## The question and what was known, by the source

- G. Cherlin and S. Shelah (2007) asked whether an algorithm can decide if a finite list of finite connected graphs has a weakly universal graph. By 4 the answer is no. By the source they asked it also for a single forbidden graph; the theorem is about finite lists.
- Cherlin (2011) proved undecidability when finitely many *induced* subgraphs are forbidden. There a constraint can also prescribe that two vertices are not joined.
- Cherlin, Shelah and N. Shi (1999) have a criterion from model theory for strong universality.

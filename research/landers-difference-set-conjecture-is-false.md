---
rg: 2
id: landers-difference-set-conjecture-is-false
kind: claim
title: "The abelian group C_9 x C_8^3 x C_2^5 contains a (147456, 73536, 36672) difference set, so Lander's conjecture on cyclic Sylow subgroups is false (Gu, Lean proof)"
---
**Source.** Qiyuan Gu, *A counterexample to Lander's conjecture on abelian difference sets*, [paper](https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/blob/1977c045ed5d2dc966952e7d06405c4764608010/lander-conjecture/paper/lander_counterexample.tex) in a public repository, version of 15 December 2026, Theorem 1.3. Lean: [`Lander.lean`](https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/blob/1977c045ed5d2dc966952e7d06405c4764608010/lander-conjecture/lean/Lander.lean), theorems `lander_counterexample`, `not_lander_conjecture` and `flss_question_6_8`.

**Status.** Reported, with a Lean proof. Not refereed; we know of no run by a registry. The paper says that GPT-6.3 Astra found the construction and the proof under the substantial direction of the author, and that Claude Opus 5.5 wrote the text and the Lean files. The repository is named "Wikipedia Open Math Problem LLM Experiment".

**What we checked** (16 December 2026). We read the Lean statements with all definitions, the final theorems with their short proofs, and the introduction of the paper. A script found no `sorry` in the Lean files. We did not run Lean and did not check the proof. By the paper a list of the 73536 elements of `D` is public (doi:10.5281/zenodo.25184584), with a program that computes `|D ∩ (D+g)|` for every `g` from this list alone. Files with the same names are in the repository, in `lander-conjecture/paper/anc/`. We did not run the program.

## Statement

Let `G` be a finite group of order `v`. A subset `D` with `k` elements is a *`(v, k, λ)` difference set* if every `g ≠ 1` in `G` can be written as `x y^-1` with `x, y` in `D` in exactly `λ` ways. Its *order* is `n = k - λ`. It is a *Hadamard difference set* if `(v, k, λ) = (4u^2, 2u^2 - u, u^2 - u)` for some `u`. Write `C_m` for the cyclic group of order `m`.

**Theorem.** The group `C_9 × C_8^3 × C_2^5` contains a `(147456, 73536, 36672)` difference set. It is a Hadamard difference set with `u = 192`, and its order is `192^2`.

**Lander's conjecture** (1983). If an abelian group of order `v` contains a difference set of order `n`, with `1 < k < v/2` as the paper assumes throughout, and a prime `p` divides both `v` and `n`, then the Sylow `p`-subgroup is not cyclic.

It is false: take `p = 3`. Both `v = 2^14 · 3^2` and `n = 2^12 · 3^2` are divisible by 3, and the Sylow 3-subgroup of the group above is `C_9`.

**Also in the paper, without Lean.** For all `r, s ≥ 0` the group `C_9 × C_8^3 × C_4^r × C_2^(5+2s)` contains a Hadamard difference set with `u = 192 · 2^(r+s)`. This is reported only; the route below does not cover it.

## The question and what was known, by the source

- K. Leung, S. Ma and B. Schmidt (2004) proved the conjecture when `n` is a power of a prime greater than 3.
- T. Feng, K. Leung, B. Schmidt and K. Smith (2014) asked in Question 6.8 whether `C_9 × H` contains a Hadamard difference set for some abelian group `H` of order `2^(2a)` with `a ≥ 4`. By the theorem the answer is yes, with `a = 7`.
- The paper leaves open which of the values `a = 4, 5, 6` occur.

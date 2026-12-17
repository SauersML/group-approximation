---
rg: 2
id: core-with-petals-and-selector-cover-thresholds
kind: claim
title: "A common core with many disjoint petals, and thresholds in Talagrand's selector covers"
---

An example about upper bounds for selector processes over classes of sets. With one threshold for all covering sets the bound does not hold for this class with any universal constant. With a threshold for each covering set the statement is true, by a theorem of Park and Pham.

**The question is by** Michel Talagrand, *Are many small sets explicitly small?*, STOC 2010, pages 13–36, Conjectures 5.2 and 5.3: https://michel.talagrand.net/prizes/small.pdf (DOI 10.1145/1806689.1806693).

**Status (17 December 2026).** Proved by an AI agent and read line by line by a second one, who found it correct. No human expert has looked at it. We found no earlier answer. The search was short, and nobody else has repeated it.

## The question

`S` is a finite set and `0 < p < 1`. The random set `X ⊂ S` contains each point with probability `p`, independently. For a class `A` of subsets of `S` put

`E_p(A) = E sup_(J in A) |J ∩ X|`.

There are two cheap ways to bound `E_p(A)` from above by a multiple of a number `M ≥ 1`:

- every `J` in `A` has at most `M` points;
- the union bound works, that is `Σ_(J in A) (p|J|/M)^M ≤ 1`.

Conjecture 5.3 says that a mixture of the two is always the reason. There should be a universal `L` such that for every `A` with `E_p(A) ≥ 1`, and with `M = L E_p(A)`, some class `B` satisfies

1. for every `I` in `A` there is a `J` in `B` with `|I \ J| ≤ M`;
2. `Σ_(J in B) (p|J|/M)^M ≤ 1`.

Conjecture 5.2 says the same through a number `Ψ(A)`. This is the infimum of all `M ≥ 1` for which there are classes `A_1`, `A_2` such that every `I` in `A` lies in some `I_1 ∪ I_2` with `I_1` in `A_1` and `I_2` in `A_2`, every set in `A_1` has at most `M` points, and `A_2` satisfies the union bound. The conjecture is `Ψ(A) ≤ L E_p(A)` whenever `E_p(A) ≥ 1`.

## The example

**Theorem.** For every `M_0 ≥ 1` there are `S`, `p` and `A` with `1 ≤ E_p(A) ≤ 4` such that no number `M` in `(0, M_0]` has a class `B` with (1) and (2). So, as we read the printed wording, no universal `L` serves this family of examples in 5.2 or in 5.3.

The class is a common core with many small petals. Let `p = 1/m`. Take a core `J_0` with `m` points and `m^2` disjoint petals `C_i` with `n` points each, and let `A` consist of the sets `J_0 ∪ C_i`.

**Why.** The core gives 1 to the expectation and the petals give about 2. A covering set must contain most of the core, so its value `p|J|` is about 1. A union bound over `m^2` sets with `p|J|` about 1 is far too expensive. Without the core, the petals alone would pass the union bound easily.

The gap is not bounded: in these examples `E_p(A) ≤ 4`, but `Ψ(A)` is at least a constant times `log|S| / log log|S|`.

## With a threshold for each covering set

In (1) and (2) one number `M` serves as the size and as the exponent for all covering sets. Now give each covering set `J` its own threshold `k_J`:

**Theorem (Park and Pham).** There is a universal `L` such that for every `A` with `E_p(A) > 0` there is a family of pairs `(J, k_J)`, with whole numbers `1 ≤ k_J ≤ |J|`, such that

- if `I` is in `A` and `Y ⊂ I` has at least `L E_p(A)` points, then `|Y ∩ J| ≥ k_J` for some pair;
- `Σ binom(|J|, k_J) p^(k_J) ≤ 1/2`.

This is Conjecture 5.7 of the same paper for indicator functions, proved by Jinyoung Park and Huy Tuan Pham, https://arxiv.org/abs/2204.10309 (Annals of Mathematics 199, 2024). Their theorem gives sets `J` with `Σ p^(|J|) ≤ 1/2`; take `k_J = |J|`. In the example above the pairs `(J_0, 3)` and `(C_i, 3)` do it for sets `Y` with at least 5 points, once `m ≥ n^3`.

## Credit

The question and both upper bounds are Talagrand's. The positive theorem is Park and Pham's. The example is a small remark. It does not touch the other conjectures of the paper.

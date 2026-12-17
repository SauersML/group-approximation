---
rg: 2
id: core-with-petals-and-selector-cover-thresholds
kind: claim
title: "A common core with many disjoint petals, and thresholds in Talagrand's selector covers"
---

An example about upper bounds for selector processes over classes of sets. Conjectures 5.2 and 5.3 use one covering set for each member of the class, up to a small rest. For the classes below this bound does not hold with any universal constant. If several covering sets may share one member, each with its own threshold, the statement is true, by a theorem of Talagrand, and of Park and Pham in general.

**The question is by** Michel Talagrand, *Are many small sets explicitly small?*, STOC 2010, pages 13–36, Conjectures 5.2 and 5.3: https://michel.talagrand.net/prizes/small.pdf (DOI 10.1145/1806689.1806693).

**Status.** AI proof, AI review, 17 December 2026. No human expert has checked it. We found no earlier answer. The search was short, and nobody else has repeated it.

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

**Theorem.** For every `M_0 ≥ 1` there are `S`, `p` and `A` with `1 ≤ E_p(A) ≤ 4` such that no number `M` in `(0, M_0]` has a class `B` with (1) and (2). We read the order of the choices in 5.2 and 5.3 as follows: first `L`, then `S`, `p` and `A`, and `B` last. In this reading no universal `L` works for the classes below.

The class is a common core with many small petals. Let `p = 1/m`. Take a core `J_0` with `m` points and `m^2` disjoint petals `C_i` with `n` points each, and let `A` consist of the sets `J_0 ∪ C_i`.

**Why.** The core gives 1 to the expectation and the petals give about 2. A covering set must contain most of the core, so its value `p|J|` is about 1. A union bound over `m^2` sets with `p|J|` about 1 is far too expensive. Without the core, the petals alone would pass the union bound easily.

The gap is not bounded: in these examples `E_p(A) ≤ 4`, but `Ψ(A)` is at least a constant times `log|S| / log log|S|`.

## More pieces do not help

The paper asks whether the two bounds "and their mixtures" are the only way. In the example above one more round of mixing is enough: `{J_0}` and the class of the petals both pass the union bound with `M = 3`. In general no fixed number of rounds is enough.

**Theorem 2.** For all whole `q ≥ 1` and all `M_0 ≥ 1` there are `S`, `p` and `A` with `1 ≤ E_p(A) ≤ 3q + 1` for which the following is impossible: classes `A_0, A_1, ..., A_q` and numbers `M_1, ..., M_q` in `[1, M_0]` such that every `I` in `A` lies in some `I_0 ∪ I_1 ∪ ... ∪ I_q` with `I_j` in `A_j`, every set in `A_0` has at most `M_0` points, and `Σ_(J in A_j) (p|J|/M_j)^(M_j) ≤ 1` for `j = 1, ..., q`.

Given `L`, take `M_0 = max(1, L(3q + 1))`. The class is a tree of petals with `q + 1` levels.

If the number of pieces is not bounded in advance and only the sum of the `M_j` has to be at most `L E_p(A)`, these examples are no obstacle: give each level its own class with `M_j = 3`. We do not know whether that form is true.

## With a threshold for each covering set

In (1) and (2) one set `J` has to contain almost all of `I`, and one number `M` serves as the size and as the exponent. Now let several covering sets share one `I`, and give each covering set `J` its own threshold `k_J`:

**Theorem (Talagrand; Park and Pham).** There is a universal `L` such that for every `A` with `E_p(A) > 0` there is a family of pairs `(J, k_J)`, with whole numbers `1 ≤ k_J ≤ |J|`, such that

- if `I` is in `A` and `Y ⊂ I` has at least `L E_p(A)` points, then `|Y ∩ J| ≥ k_J` for some pair;
- `Σ binom(|J|, k_J) p^(k_J) ≤ 1/2`.

This is Conjecture 5.7 of the same paper for indicator functions. Jinyoung Park and Huy Tuan Pham, https://arxiv.org/abs/2204.10309 (Annals of Mathematics 199, 2024), proved 5.7 for all weights. By their account versions of it for indicator functions are due to Talagrand, *Selector processes on classes of sets*, Probab. Theory Related Fields 135 (2006), 471–486, which we have not read. The theorem of Park and Pham gives sets `J` with `Σ p^(|J|) ≤ 1/2`; take `k_J = |J|`. In the example above the pairs `(J_0, 3)` and `(C_i, 3)` do it for sets `Y` with at least 5 points, once `m ≥ n^3`. All thresholds are equal there. What helps is that the core and the petal are covered by two different sets.

## Credit

The question and both upper bounds are Talagrand's. The positive theorem is Park and Pham's, after Talagrand's for classes of sets. The examples are a small remark. They do not touch the other conjectures of the paper.

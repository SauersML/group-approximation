---
rg: 2
id: existentially-closed-groups-with-few-automorphisms
kind: claim
title: "For every uncountable regular κ some κ-existentially closed group of cardinality λ > κ has only λ automorphisms (Corson and Shelah; Brescia)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Samuel M. Corson and Saharon Shelah, [*On κ-existentially closed groups with few automorphisms*](https://arxiv.org/abs/2610.39700), arXiv 2610.39700v1, 29 October 2026, Theorem 1; Mattia Brescia, [*Complete existentially closed groups at successor cardinals*](https://arxiv.org/abs/2612.00501), arXiv 2612.00501v1, 30 November 2026, Theorem 1.3 and Corollary 1.4.

**Statement.** A group `G` is `κ`-existentially closed if every system of fewer than `κ` equations and inequations with coefficients in `G` that has a solution in some larger group has one in `G`. A group is complete if its center is trivial and all its automorphisms are inner.
1. (Corson and Shelah.) If `κ` is regular and uncountable, `μ > κ` and `λ = 2^μ`, then some `κ`-existentially closed group of cardinality `λ` has exactly `λ` automorphisms.
2. (Brescia.) Let `κ` be uncountable, `θ ≥ κ` regular and `λ = θ^+`. There is a complete `κ`-existentially closed group of cardinality `λ` if and only if `λ^(<κ) = λ`. For every uncountable `κ` such a group exists in cardinality `(2^κ)^(++)`.

**The question it answers.** Kaya and Kuzucuoğlu asked in the Kourovka Notebook (20.40) whether such a group with `κ` regular and `λ > κ` always has `2^λ` automorphisms. For uncountable `κ` both papers answer no, independently and in ZFC. In cardinality `κ` itself, for regular `κ`, there are always `2^κ` automorphisms.

**What it gives us.** It goes with `countable-groups-embed-in-countable-existentially-closed-groups`, which is about the case of finite systems.

---
rg: 2
id: noncommutative-rational-formulas-have-hitting-lists
kind: claim
title: "One short list of rational matrix tuples detects every nonzero noncommutative rational formula of bounded size, and computes ranks over the free skew field (OpenAI)"
---
**ESTABLISHED (literature import)** by `noncommutative-formulas-have-hitting-lists-via-openai`. The theorem is due to
OpenAI, [*Polynomial Hitting Lists for Noncommutative Rational Formulas*](https://github.com/openai/math/tree/main/preprints/Polynomial-Hitting-Lists-for-Noncommutative-Rational-Formulas-September-24-2026), 24 September 2026.

**In plain words.** Take a formula in variables that do not commute, with plus, times and inverse. Is it zero, or does it only look
complicated? It suffices to insert the matrices of one fixed list, which is short and easy to write down and does not depend on the
formula, only on its size and on the number of variables.

**Statement.** The size of a formula is its number of vertices as a tree. A formula is admissible if it can be evaluated at some tuple of
rational matrices, and nonzero if one of its values is not zero.
1. There is a deterministic algorithm that, given `n` and `s` in unary, writes down in time polynomial in `n + s` a finite list of
   `n`-tuples of rational square matrices, such that every nonzero admissible formula over `Q` in `n` variables of size at most `s`
   has a defined and invertible value at one tuple of the list.
2. For `a`, `b`, `k` there is a list of tuples `X = (X_1, ..., X_k)` of matrices of sizes `e`, computable in time polynomial in
   `a + b + k`, such that for all rational `a x b` matrices `A_0, ..., A_k` the rank of `A_0 + A_1 x_1 + ... + A_k x_k` over the free skew
   field is the largest value of `rank(A_0 (x) 1 + sum A_i (x) X_i) / e` on the list.

**History, as told in the paper.** With the formula in hand, polynomial algorithms were known (Garg, Gurvits, Oliveira and Wigderson;
Ivanyos, Qiao and Subrahmanyam). Lists that do not depend on the formula were known of quasipolynomial size (Arvind, Chatterjee and
Mukhopadhyay). New is the polynomial size. That the rank in part 2 is the largest value
of this quotient over all rational matrix tuples was known (Ivanyos, Qiao and Subrahmanyam; Fortin and Reutenauer for the constant
term); new is that one short list suffices. Garg, Gurvits, Oliveira and Wigderson had asked for such lists for linear matrices.

**What it gives us.** Ranks over the free skew field are von Neumann dimensions over free groups. Let `F` be the free group on
`x_1, ..., x_k`. Its Linnell skew field contains the free skew field on the `x_i`, so by
`linnell-dimension-equals-skew-field-rank` the kernel of the matrix `A_0 + sum A_i x_i`, acting on `l^2(F)^b`, has dimension `b` minus the
rank in part 2. So this dimension is found with finitely many matrices from a list known in advance, exactly and not only in the
limit. That the skew fields fit together is classical (Lewin, Linnell) and not from the paper.

**Not said.** Coefficients are rational. The time to evaluate a formula with very large constants is not counted.

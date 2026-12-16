---
rg: 2
id: gopalan-servedio-square-root-bound-fails
kind: claim
title: "Reported: For every C > 0 there is a nonconstant Boolean function f whose linear Fourier coefficients have a sum larger than C times the square root of the degree of f (OpenAI)"
---

**REPORTED (2026-12-16), not compared with the paper by a second reader.** So this page has no route. The theorem is reported from a paper of OpenAI and is not a result of this repository:
OpenAI, [*Unbounded Violations of the Square-Root Degree Bound*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Unbounded-Violations-of-the-Square-Root-Degree-Bound-September-26-2026/Unbounded-Violations-of-the-Square-Root-Degree-Bound-September-26-2026.pdf), 26 September 2026, Theorem 1.1.

**Statement.** For a function `f: {-1, 1}^n → {-1, 1}` and a uniform random point `X` of `{-1, 1}^n`, let `f̂({i})` be the mean of `f(X) X_i`, and let `deg(f)` be the degree of the real multilinear polynomial that represents `f`. For every real `C > 0` there are an integer `n ≥ 1` and a nonconstant such `f` with

`f̂({1}) + ... + f̂({n}) > C √deg(f)`.

**The question it answers.** Gopalan and Servedio conjectured that the sum is at most `√deg(f)`; the paper refers to O'Donnell's problem list. The bound `√n` follows from the Cauchy–Schwarz inequality. The theorem shows that no constant multiple of `√deg(f)` is enough.

The same list has a sharper proposal: the sum is at most the mean of `|X_1 + ... + X_d|` for `d = deg(f)`. The paper reports that Wang proved it for `d = 1` and `d = n - 1`, and that Kudin and Pašalić proved it for `d = 2, 3` and refuted it for `d = 4`. A counterexample to the sharper proposal need not violate the bound with the square root.

**What it gives us.** No page of ours uses it yet.

**What it leaves open.** How large the sum can be for a given degree. It is at most `deg(f)` for every Boolean `f`; the paper derives this from the formula for the total influence. The paper says that it obtains no useful bounds for the number `n` of variables in its construction.

**What we checked.** The author of this page read the statement of the theorem and the introduction in the paper, not the proof. OpenAI's list names a Lean proof of the theorem ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/192.md)); we did not run it.

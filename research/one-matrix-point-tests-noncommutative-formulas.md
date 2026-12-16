---
rg: 2
id: one-matrix-point-tests-noncommutative-formulas
kind: claim
title: "One explicit tuple of matrices of polynomial size detects every nonzero noncommutative formula of bounded size, over all fields of a given characteristic (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*One Rational Matrix Hitting Point for Noncommutative Formulas*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/One-Rational-Matrix-Hitting-Point-for-Noncommutative-Formulas-September-24-2026/One-Rational-Matrix-Hitting-Point-for-Noncommutative-Formulas-September-24-2026.pdf), 24 September 2026, Theorem 1.1.

**Statement.** A formula in noncommuting variables `x_1, ..., x_n` is a tree with variables and scalars at the leaves and with `+` and ordered `×` at the other vertices; its size is the number of vertices. There is a deterministic algorithm that, given `n, s >= 1`, writes down a tuple `T` of `n` rational matrices of size
`d x d`, `d <= 2 n s^2`, in time polynomial in `n` and `s`, such that `f(T) ≠ 0` for every field `F` of characteristic zero and every nonzero element `f` of the free algebra `F<x_1, ..., x_n>` that has a formula of size at most `s`.

A second paper allows inverses. A rational formula may also use inversion; call it admissible if it can be evaluated (all inverses exist) at some tuple of rational square matrices, and nonzero if one of these values is not zero. For `n, s >= 1` a deterministic algorithm writes down, in time polynomial in `n + s`, a finite list
of tuples of rational matrices such that every nonzero admissible rational formula over `Q` with `n` variables and size at most `s` can be evaluated at some tuple of the list and has an invertible value there.

**In positive characteristic.** A third paper: OpenAI, [*Uniform Matrix Hitting Points in Every Positive Characteristic*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Uniform-Matrix-Hitting-Points-in-Every-Positive-Characteristic-October-4-2026/uniform-matrix-hitting-points-positive-characteristic.pdf), 4 October 2026, main theorem. There is a deterministic algorithm that, given a prime `p` and `n, s >= 1`, writes down, in time polynomial in `n`, `s` and `log p`, one tuple `T` of `n` matrices of size `d x d` over the field with `p` elements, `d = O(n^3 s^6)`,
such that `f(T) ≠ 0` for every field `F` of characteristic `p` and every nonzero `f` in `F<x_1, ..., x_n>` that has a formula (without inverses) of size at most `s`.

**The question it answers.** Black-box identity testing for noncommutative formulas in deterministic polynomial time. Known were a randomized test (Bogdanov and Wee), deterministic tests that look inside the formula (Raz and Shpilka), and deterministic lists of quasipolynomial size (Forbes and Shpilka; with inverses Arvind, Chatterjee and Mukhopadhyay).

**What it gives us.** A test for free groups. A word `w` of length `l >= 1` in `x_1, ..., x_n` and their inverses gives the rational formula `(w - 1) x_1 x_1^{-1} ... x_n x_n^{-1}`, of size at most `3l + 5n + 1`. It can be evaluated exactly where all `x_i` are invertible, and has the value `w - 1` there. If `w` is not trivial in the free group, the formula is nonzero, since free groups embed in `GL_2(Q)`. So the list for `n` and
`3l + 5n + 1` contains a homomorphism `T : F_n -> GL_d(Q)` for which `T(w) - 1` is invertible: `T(w)` does not have the eigenvalue 1. One list of polynomial size serves all nontrivial words of length at most `l`. (This remark is ours.)

**What it leaves open.** For rational formulas the theorem gives a list of tuples and not one tuple.

---
rg: 2
id: linear-programming-is-strongly-polynomial
kind: claim
title: Linear programs over the reals can be solved in a number of steps polynomial in the numbers of variables and constraints (OpenAI)
---

**ESTABLISHED (literature import)** by `linear-programming-is-strongly-polynomial-citation`. The result is OpenAI's, not ours.

There is a deterministic algorithm which for real `A` (`m x n`), `b`, `c` solves `max c.x subject to Ax <= b` with a number of exact arithmetic operations and comparisons that is
polynomial in `m` and `n` alone. It returns a strictly complementary pair of optimal solutions, or a feasible point with an improving ray, or a certificate of infeasibility: a vector
`y >= 0` with `y A = 0`, `y.b < 0` and at most `1 + rank A` nonzero entries. For rational input all intermediate numbers have polynomial bit length.

**What it gives us.**

- Smale's ninth problem is answered, yes.
- Linear programs with real, not rational, coefficients have a uniform algorithm. This matters for weights and lengths on groups that are not rational, where the bit length of the input makes no sense.
- By the abstract, finite turn-based mean-payoff games with perfect information and deterministic moves are strongly polynomial too.

**What it does not say.** It is not a new pivot rule for the simplex method, and it says nothing about integer programming.

Source: OpenAI, *Strongly polynomial linear programming*, 24 November 2026, https://github.com/openai/math/tree/main/preprints/Strongly-polynomial-linear-programming-November-24-2026

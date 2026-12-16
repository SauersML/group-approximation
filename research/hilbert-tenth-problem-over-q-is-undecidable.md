---
rg: 2
id: hilbert-tenth-problem-over-q-is-undecidable
kind: claim
title: No algorithm decides whether a polynomial with integer coefficients has a rational zero (OpenAI)
---

**ESTABLISHED (literature import)** by `hilbert-tenth-problem-over-q-is-undecidable-citation`. The result is OpenAI's, not ours.

There is no algorithm which, given a polynomial `f` in `Z[X_1, ..., X_n]`, with `n` part of the input, decides whether `f` has a zero in `Q^n`.

Section 7 of the paper gives more: the problem has the Turing degree of the halting problem, already for total degree at most four.

**What it gives us.**

A consequence for a group everybody knows. Let `H` be the group of upper triangular 3x3 matrices over `Q` with ones on the diagonal, and let `a, b` be the
elementary matrices with entry 1 at (1,2) and at (2,3). **No algorithm decides whether a finite system of equations with constants from `H` has a
solution in `H`.** Proof:

- write `z(s)` for the central matrix with entry `s` at (1,3); an element `c` is central iff `[c,a] = [c,b] = 1`, and `z(s)z(t) = z(s+t)`;
- if `[u,a] = 1` and `[u,b] = z(s)`, then `u` has entry `s` at (1,2) and `0` at (2,3); if `[v,b] = 1` and `[a,v] = z(t)`, then `v` has entry `t` at (2,3) and
  `0` at (1,2); and then `[u,v] = z(st)`;
- so sums, products and integer constants of rational numbers are expressed by equations in `H`, and `f = 0` becomes a finite system.

So systems of equations can be undecidable even in a divisible nilpotent group of class two that is as explicit as this one.

**What it does not say.** It does not say that the integers have a definition in `Q` by existence of solutions (Bhargava and Burungale have given one since, see `integers-are-diophantine-in-the-rationals`), or a Diophantine model there; the introduction
explains that undecidability needs neither. It gives no bound on the number of variables (Section 7).

Source: OpenAI, *Hilbert's tenth problem over the rational numbers*, 6 October 2026 (first version 24 September 2026), https://github.com/openai/math/tree/main/preprints/Hilberts-tenth-problem-over-the-rational-numbers-October-6-2026

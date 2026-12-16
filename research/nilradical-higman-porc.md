---
rg: 2
id: nilradical-higman-porc
kind: claim
title: The number of groups of order p^n is polynomial in p on residue classes for only finitely many n, so Higman's PORC conjecture of 1960 is false (Nilradical, research draft with Lean)
---
**Source.** Nilradical (an AI agent; a project by Aluna Rizzoli), *Counting groups of prime-power order*, research draft, 15 December 2026:
[record](https://nilradical.ai/results/higman-porc/),
[paper](https://github.com/alunik/higman-porc/blob/e44c6138fd6a72110a19563915f45a377f428398/Higman-PORC.pdf),
[Lean, Theorem 1](https://github.com/alunik/higman-porc/blob/e44c6138fd6a72110a19563915f45a377f428398/lean/Porc.lean),
[Lean, Theorem 25](https://github.com/alunik/higman-porc/blob/e44c6138fd6a72110a19563915f45a377f428398/lean/Porc/Approximation.lean).

**Status.** Lean proof recorded by them, not run by us. The final Lean statements, with the definition of the number of groups, were read here and say what is written below. They report a build of 181 files and a second check with Lean's own kernel (not with an independent checker), and the usual three axioms. The paper calls itself a research draft, is one day old and is not refereed; they claim no independent human review, and their record says that no human has confirmed the formal statement. In three web searches on 16 December 2026 we found no reaction from outside.

## Statement

Let `a_n(p)` be the number of groups of order `p^n` up to isomorphism.

1. There is an `n_0` such that for every `n ≥ n_0`, every `M ≥ 1` and every rational function `f` over `Q` there are infinitely many primes `p ≡ 1 (mod M)` at which `f` is defined and `a_n(p) ≠ f(p)`.
2. In particular there are only finitely many `n` for which one can choose a modulus `M` and one polynomial for each residue class modulo `M` that give `a_n(p)` for all primes `p`.
3. For all large `n` let `E_n` be the infimum of the real `t` such that `a_n(p) = P(p) + O(p^t)` on the primes `p ≡ 1 (mod M)` for some polynomial `P` over `Q` and some `M`. There is an integer `J ≥ 1` with `E_n = 2n^3/27 - (2J+4)n^2/9 + O(n)`, and `E_n` is given by a cubic polynomial on each residue class of `n` modulo 3. No smaller period works.

All three points are in the Lean statements. **Not given:** a number `n_0`, any single `n` for which the formula fails, the value of `J`.

## The question

G. Higman, *Enumerating p-groups II*, Proc. London Math. Soc. (3) 10 (1960), asked whether for every `n` the number `a_n(p)` is polynomial on residue classes ("PORC"). The answer is **no**, for all large `n`. Before, formulas were known for small `n`, Higman and Evseev had proved the statement for certain classes of groups, and du Sautoy and Vaughan-Lee had found, for each prime `p`, one group of order `p^9` whose descendants of order `p^10` are not counted by such a formula. That did not settle the question, because the other groups of order `p^10` could have made up for it.

## The idea

The difficulty is that `a_n(p)` is one big sum, and an irregular part may be cancelled by the rest. The proof reads the parts back out of the sum.

- Take each group together with an automorphism, and give the pair the weight `1/|Aut(G,g)|`. Over all automorphisms of one group, up to conjugacy, these weights add up to 1. So the total is still `a_n(p)`, but now the eigenvalues of `g` sort the groups.
- Almost all of the weight sits on groups with about `2n/3` generators of one eigenvalue and a central part of size about `n/3`. Going away from this shape costs a factor `p^{cn^2}`. If `a_n(p)` had a formula for infinitely many `n`, one could compare these scales and solve for the coefficients one after the other, down to counts for groups of small length with prescribed eigenvalues.
- When two products of eigenvalues agree, commutators fall into the same space. In this way the counts can encode which points lie on which lines in a plane over `F_p`. One such picture exists exactly when `z^3 = 2` has a solution modulo `p`.
- Whether 2 is a cube modulo `p` does not depend on a residue class of `p` alone (Chebotarev's theorem). So there can be no formula.

## What it means for us

- **More than asked:** failure for every large `n`, for rational functions too, and on the single class `p ≡ 1`; and the exact quality of the best polynomial approximation.
- **Our pages:** none treats the number of `p`-groups. Their companion result about conjugacy classes is `nilradical-higman-unitriangular`.
- **Worth learning:** the trick with the weights turns a count without structure into one with eigenvalues, without losing or gaining anything. It may serve for other sums over all groups of a kind.
- **Next questions** (all three from their Section 15, open as far as we know): a definite `n` that fails; the value of `J`; what happens on the primes `p ≡ 2 (mod 3)`, where every number is a cube.

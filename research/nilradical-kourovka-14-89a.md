---
rg: 2
id: nilradical-kourovka-14-89a
kind: claim
title: The coclass of a finite p-group is bounded by a function of its abundance alone, the same function for all primes p (Kourovka 14.89(a), answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-14-89a/),
[Lean theorem `Kourovka1489.kourovka_14_89a`](https://github.com/alunik/kourovka-lean/blob/340752ade95cb80178f70ec1ad95d8204a9adef1/Kourovka/Problem1489a/Kourovka1489/Solution.lean#L99),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/fa4c5507baed52188aea8417a42b80fc654fcaf7/docs/walkthroughs/14.89a.md).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and the definitions it uses and compared them with the statement below. Their record reports a clean build, a check by the Lean kernel, Nanoda (a second, independent proof checker) and only the usual three axioms. Not refereed. A person in their project accepted the formal statement; the record names no outside mathematician who has read the proof. The result answers part (a) of the problem. By their record, part (b) was answered by A. Jaikin-Zapirain; the Notebook prints no answer.

## Statement

Let `P` be a group of order `p^m`, `p` prime, and write `m = 2n + e` with `e = 0` or `1`. By a theorem of P. Hall the number of conjugacy classes of `P` is `n(p²−1) + p^e + a(p²−1)(p−1)` for an integer `a ≥ 0`, the abundance of `P`. For every `a` there is a number `r` such that `m − c ≤ r` for all primes `p` and all such `P` of abundance `a`, where `c` is the nilpotency class of `P`.

No value of `r` is given in the statement.

## The question

Kourovka Notebook 14.89(a), E. A. O'Brien and A. Shalev, communicated by G. Fernández-Alcober, 1999: is there a bound for the coclass `m − c` that depends only on `a`? **Answer: yes.** Part (a) is answered as printed.

**Earlier work, by their record.** J. Poland treated abundance zero. A. Jaikin-Zapirain bounded the order of `P` by a function of `a` and `p`; this bounds the coclass too, but not uniformly in `p`. It is used here for small primes.

## The idea

The coclass counts how often a factor `γ_i/γ_{i+1}` of the lower central series is larger than `p`, with multiplicity. Go through the quotients `P/γ_{i+1}` one after the other. The abundance never decreases, so it goes up at most `a` times. Consider a factor of order `p²` at which it does not go up. Then the number of classes grows as little as it possibly can, and every class outside the new central subgroup absorbs all its translates. This makes the commutator maps between the factors as surjective as possible. For large `p` the Jacobi identity allows this only for a bounded number of factors, at most `6a + 22` for each value of the abundance. For small `p` a bound of Jaikin-Zapirain for the order of `P` is enough.

## What it means for us

- **More than asked:** nothing in the statement.
- **Our pages:** none, the subject is outside ours. `nilradical-kourovka-14-90` uses this result.
- **Next question:** none that we would take up.

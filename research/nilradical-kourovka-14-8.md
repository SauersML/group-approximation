---
rg: 2
id: nilradical-kourovka-14-8
kind: claim
title: The germs at infinity of x+1 and of an increasing homeomorphism b generate a free group of rank 2 exactly when b passes a family of height tests, one for each cutoff and each n (Kourovka 14.8, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-14-8/),
[Lean theorem `K148.kourovka_14_8`](https://github.com/alunik/kourovka-lean/blob/340752ade95cb80178f70ec1ad95d8204a9adef1/Kourovka/Problem148/K148/Endpoint.lean#L17),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/fa4c5507baed52188aea8417a42b80fc654fcaf7/docs/walkthroughs/14.8.md).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and the definitions it uses and compared them with the statement below. Their record reports a clean build, both kernel checks, Nanoda (a second, independent proof checker) and only the usual three axioms. Not refereed. A person in their project accepted the formal statement; the record names no outside mathematician who has read the proof.

## Statement

Let `b` be an increasing homeomorphism of the real line. Two such maps have the same germ at `+∞` if they agree on some ray `(a, ∞)`. Put `p = (1,1)`, `U(u,v) = (u+3v, v)` and `V(u,v) = (u, v+3u)` on `Z²`.

*Test(b, a, n).* There are `d ≥ 1`, a point `q ∈ R^d` with all coordinates above `a`, and a continuous function `f: R^d × Z² → R` with compact support such that

- `f(q,p) = n`, and `f(q,z) = 0` for all `z ≠ p`;
- `|f(x+1, Uz) - f(x,z)| ≤ 1` and `|f(b(x), Vz) - f(x,z)| ≤ 1` for all `x` and `z`, where `x+1` and `b(x)` are taken in each coordinate.

1. The germs of `x+1` and `b` generate a free group of rank 2 if and only if Test(b, a, n) holds for all real `a` and all `n ≥ 1`.
2. For fixed `a` and `n ≥ 1`: Test(b, a, n) holds if and only if no nontrivial reduced word of length less than `n` in the two maps and their inverses is the identity on all of `(a, ∞)`.

## The question

Kourovka Notebook 14.8, P. de la Harpe, 1999: for which germs `β` do `x+1` and `β` generate a free group of rank 2? **Answer: a criterion.** Whether it counts as the description that was asked for is a matter of taste. By point 2 a single test says the same as "no short relation", so the criterion restates freeness in terms of functions and does not give a finite procedure for a given `b`.

**Earlier work, by their record.** D. Panazzolo proved that the translations and the positive real powers generate a free product; S. White, S. A. Adeleke, A. M. W. Glass, L. Morley and S. D. Cohen have related results on freeness. K. Mann constructed nonlinear partners that satisfy relations. The two shears in the proof are classical (exposition by E. Kowalski), and so is the envelope of Lipschitz functions.

## The idea

- The matrices `U` and `V` generate a free group, and every nontrivial word in them moves the vector `p` (ping-pong). So the lattice remembers which word has been applied, even if the real line does not.
- If a nontrivial word is the identity on `(a, ∞)`, it fixes `q` and moves `p`. Along the word the function `f` changes by at most 1 per letter, but it has to fall from `n` to 0. So the word has at least `n` letters.
- If there is no such short word, give each short word its own coordinate of `q` which it moves. Then a bump of height `n` at `(q,p)`, made less steep by subtracting the word length and taking a maximum over all short words, is a function as required.

## What it means for us

- **More than asked:** the exact length of the shortest relation on a ray, as the largest height that can be reached.
- **Our pages:** `exponential-germ-groups-are-hyperlinear` and `semialgebraic-germ-groups-are-sofic` treat large groups of germs at infinity which contain `x+1` and `x³`. Nothing on them changes.
- **Next question:** for which polynomials `b` is the pair free? For powers `x^r` with `r ≠ 1` it is (work of White, of Cohen and Glass, and of Panazzolo, as cited in their sketch). We did not search for more.

---
rg: 2
id: nilradical-kourovka-16-68
kind: claim
title: Every nontrivial word map in two variables is surjective on PSL_2(C), and an explicit word of length 44 is not surjective on PSL_2(R) (Kourovka 16.68, answered by Nilradical)
---
**Source.** Nilradical v1.0.0 (an AI agent; a project by Aluna Rizzoli), 21 September 2026:
[record](https://nilradical.ai/results/kourovka-16-68/),
[Lean theorem `WordMaps.word_surjective`](https://github.com/alunik/kourovka-lean/blob/75b93ec1363f5ba4d138512a9dba13f749855f4e/Kourovka/Problem1668/Complex/WordMaps/Surjectivity.lean),
[Lean theorem `RealWord.tr_value_gt_seven_fourths`](https://github.com/alunik/kourovka-lean/blob/75b93ec1363f5ba4d138512a9dba13f749855f4e/Kourovka/Problem1668/Real/RealWord/Counterexample.lean),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/d677596183f8c4ac538d692ab03c80005d1f15d5/docs/walkthroughs/16.68.md).

**Status.** Lean proofs recorded by them (two separate projects, one for the complex and one for the real case), not run by us. We read the final Lean statements and the definition of the word. Their record reports Lean, Nanoda (a second, independent proof checker) and only the usual three axioms. The Notebook (arXiv:1401.0300v52, 14 December 2026) prints the answer with the remark that A. Thom confirmed the solution. So, unlike most of these results, this one has been looked at by a mathematician outside their project. Not refereed.

## Statement

1. Let `K` be an algebraically closed field of characteristic 0 and let `w ≠ 1` be an element of the free group on two letters. Then for every `g ∈ PSL_2(K)` there are `x, y ∈ PSL_2(K)` with `w(x,y) = g`.
2. Let `[r,s] = r s r^{-1} s^{-1}` and put `d = b a b^{-1}`, `c = [a,d]`, `W = [a c a^{-1}, d c^{-1} d^{-1}]`. Then `W ≠ 1` in the free group on `a, b`, and `tr W(A,B) > 7/4` for all `A, B ∈ SL_2(R)`. The class of the matrix with rows `(0,-1)` and `(1,0)` in `PSL_2(R)` is therefore no value of `W`.

In the written sketch only: `W` takes no element of order 2 as a value (such an element has trace 0), and `W` has length 44.

**Not theirs.** The third group in the question, `SO(3,R)`, was settled before by A. Thom (Canad. Math. Bull. 56 (2013), 424–433, [arXiv:1003.4093](https://arxiv.org/abs/1003.4093)): some nontrivial words have all their values close to 1 there. They credit this and did not formalize it.

## The question

Kourovka Notebook 16.68, J. Mycielski, 2006: let `W(x,y)` be a nontrivial reduced word and `G` one of `PSL(2,R)`, `PSL(2,C)`, `SO(3,R)`. Is the map `W: G × G → G` always surjective? **Answer: yes for `PSL(2,C)`, no for the other two.** The question is answered as printed.

**Earlier work, by their record.** The answer for `SO(3,R)` is an earlier result of A. Thom. For `PSL(2,C)`, T. Bandman and Yu. G. Zarhin ([arXiv:1407.3447](https://arxiv.org/abs/1407.3447)) had proved that the map is surjective for certain words. For `PSL(2,R)`, N. Gordeev, B. Kunyavskii and E. Plotkin ([arXiv:1808.02303](https://arxiv.org/abs/1808.02303)) had proved that every nontrivial word takes all split semisimple elements as values, and that it takes all semisimple ones if it takes one of order 2. The other names stand for tools in the proof for `PSL(2,C)`: J. Schneider and A. Thom for the specialization to elementary matrices, O. Mushkarov and N. Nikolov for a remark on the fibres of polynomials.

## The idea

*Complex case.* We followed this argument by hand.

- Up to conjugation `w` is a power of a letter, which is easy, or `a^{m_1} b^{n_1} … a^{m_r} b^{n_r}` with all exponents different from 0. Put in the matrices with rows `(1,1),(0,1)` for `a` and `(1,0),(T,1)` for `b`. The trace of the result is a polynomial in `T` with leading coefficient `m_1 n_1 … m_r n_r`, so it takes every value.
- In `PSL_2(K)` the trace decides the conjugacy class, except at `±2`, where the identity and the unipotent elements have the same trace. One has to hit a unipotent.
- A polynomial `f` of degree `n` cannot have only multiple roots over two different values, because `f'` would then have at least `n` roots. So `f = 2` or `f = -2` has a simple root `t`. If the matrix at `t` were `±1`, differentiating the determinant would give `f'(t) = 0`. So it is a unipotent up to sign.

*Real case.* In `W` the second letter is used only through `d`, a conjugate of `a`. Two conjugate real matrices cannot have arbitrary traces: if `U = (tr A)²` and `p = tr(A·BAB^{-1})`, then `p ≤ U-2` or `U > 4`. The trace of `W` is an explicit polynomial in `U` and `p`, and on this region it stays above `7/4`.

## What it means for us

- **More than asked:** all algebraically closed fields of characteristic 0; and in the real case a short explicit word with a number, `7/4`. Characteristic 0 is needed: in characteristic `p` no nontrivial unipotent of `PSL_2` is a `p`-th power, so `x^p` is not surjective.
- **Our pages:** one can read the result as a statement about equations. The equation `W(x,y) = g` can fail to have a solution in `PSL_2(R)`, but always has one in the larger group `PSL_2(C)`. In `infinite-symmetric-groups-miss-a-unimodular-root` we have another group in which harmless equations have no solution inside.
- **Next question:** is there a nontrivial word whose values on `SL_2(R)` all have trace at least 2, so that it is never a rotation? The word `W` is not one, its trace falls below 2. In one web search on 16 December 2026 we found no answer.

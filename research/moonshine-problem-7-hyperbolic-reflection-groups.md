---
rg: 2
id: moonshine-problem-7-hyperbolic-reflection-groups
kind: claim
root: true
title: "PARTLY OPEN: a complete list of the arithmetic hyperbolic reflection groups, and a proof that they are governed by modular forms with poles at cusps (Borcherds, Problems in moonshine, Problem 7); finiteness is known"
---

**PARTLY SETTLED (looked up on 2026-12-17).** The list is finite in every dimension. Over the integers it is complete in rank 3. The full list, and the reason for the connection with modular forms, are open.

**In plain words.** Take a polyhedron in curved space whose mirrors fit together like in a kaleidoscope. Some of these kaleidoscopes come from whole numbers. The problem asks for all of them, and why so many of them seem to know about modular forms.

## The question

R. E. Borcherds, [*Problems in moonshine*](https://math.berkeley.edu/~reb/papers/iccm/iccm.pdf), Problem 7 (written about 2000): find all "interesting" hyperbolic reflection groups; this includes the arithmetic ones and some others, like Conway's group of the lattice `II_{25,1}`. He guesses that there are a few thousand. And he notes a correspondence with modular forms with poles of low order at cusps that is not well understood.

**Two precise parts that are open.**

1. *The list:* all maximal arithmetic hyperbolic reflection groups up to conjugacy; or, over the integers, all reflective lattices of signature `(n, 1)` up to scaling, for every `n >= 3`.
2. *The principle:* a theorem that attaches to each reflective lattice of signature `(n, 1)` (outside a list of exceptions) a vector-valued modular form with poles at cusps whose singular theta lift is singular exactly along the mirrors. Borcherds gives evidence and many examples in *Reflection groups of Lorentzian lattices*, [arXiv:math/9909123](https://arxiv.org/abs/math/9909123).

## What is known

* **Finiteness.** There are only finitely many conjugacy classes of arithmetic maximal hyperbolic reflection groups: I. Agol, M. Belolipetsky, P. Storm and K. Whyte, [arXiv:math/0612132](https://arxiv.org/abs/math/0612132), and independently V. Nikulin, [arXiv:math/0609256](https://arxiv.org/abs/math/0609256) (Izv. Math., 2007), who uses the results of Long, Maclachlan and Reid in dimension 2 and of Agol in dimension 3.
* **Rank 3 over the integers: complete.** D. Allcock, *The reflective Lorentzian lattices of rank 3*, [arXiv:1010.0486](https://arxiv.org/abs/1010.0486): 8595 lattices up to scale, with 374 different Weyl groups in 39 commensurability classes. So the guess of a few thousand holds already here if one counts lattices, and not if one counts groups.
* **Rank 3 over some real quadratic rings:** J. McLeod, [arXiv:2612.03632](https://arxiv.org/abs/2612.03632) (December 2026), for strongly squarefree lattices, computer-assisted; 144 classes over the ring of the golden ratio.
* **Rank 4 and more: special classes only**, for example N. Bogachev, [arXiv:1610.06148](https://arxiv.org/abs/1610.06148) (maximal anisotropic lattices of rank 4 whose 1- and 2-reflections generate a subgroup of finite index).
* **Survey with open problems:** M. Belolipetsky, *Arithmetic hyperbolic reflection groups*, [arXiv:1506.03111](https://arxiv.org/abs/1506.03111) (2016).
* **The related question for signature `(2, n)`:** only finitely many lattices with `n > 14` have a stable orthogonal modular variety that is not of general type, S. Ma, [arXiv:1309.7121](https://arxiv.org/abs/1309.7121). See also `moonshine-problem-6-algebras-with-automorphic-products`.

**What we read.** The abstracts; for ranks 4 and more search excerpts. The status there may be incomplete.

## Attempts

None yet that reached a result.

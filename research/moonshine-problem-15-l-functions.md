---
rg: 2
id: moonshine-problem-15-l-functions
kind: claim
title: "Modular forms with poles at cusps, and more generally harmonic Maass forms, have L-series with functional equations and converse theorems (Diamantis, Lee, Raji and Rolen, after Bringmann, Fricke and Kent): an answer to Problem 15 of Borcherds's Problems in moonshine"
---

**ESTABLISHED by citation (2026-12-17).** This is a theorem of the authors named here and not a result of this repository; see `moonshine-problem-15-l-functions-citation`. The question was whether there is *some useful analogue*. We read the results below as a yes. What such `L`-values mean in arithmetic is largely open.

**In plain words.** A classical modular form has an `L`-function, a kind of fingerprint that carries deep arithmetic. The functions of moonshine, such as the `j`-function, grow too fast for the usual recipe: the series diverges everywhere. There is now a recipe that works for them too, by testing the coefficients against functions that decay fast enough.

**The question.** R. E. Borcherds, [*Problems in moonshine*](https://math.berkeley.edu/~reb/papers/iccm/iccm.pdf), Problem 15 (written about 2000): is there a useful analogue of `L`-functions for modular forms with poles at cusps? He suggests a regularized Mellin transform, and asks what the Hecke algebra does, since there are no eigenfunctions in the usual sense.

**Statement.** One can attach to each harmonic Maass form, in particular to each weakly holomorphic modular form, an `L`-series that depends on a test function. These `L`-series satisfy functional equations, and there are converse theorems for them. They give a summation formula for the holomorphic part of a harmonic lift of a cusp form.

## What else is known

* **Regularized values.** K. Bringmann, K.-H. Fricke and Z. A. Kent, *Special L-values and periods of weakly holomorphic modular forms*, Proc. Amer. Math. Soc. 142 (2014), 3425-3439, [doi:10.1090/S0002-9939-2014-12092-2](https://doi.org/10.1090/S0002-9939-2014-12092-2): `L`-series for weakly holomorphic modular forms and their values.
* **The `j`-function.** N. Diamantis and L. Rolen, *L-values of harmonic Maass forms*, [arXiv:2201.10193](https://arxiv.org/abs/2201.10193) (2022): the "central value" of `j`, suggested by Zagier and found by Bruinier, Funke and Imamoglu, is the value of an actual `L`-series; the formula extends to all integers and to all weakly holomorphic cusp forms.
* **Hecke operators.** P. Guerzhoy (Proc. Amer. Math. Soc. 136, 2008) replaces eigenfunctions by eigenfunctions modulo the image of the derivative `D^(k-1)`; K. Bringmann and B. Kane, [arXiv:1711.01733](https://arxiv.org/abs/1711.01733) (2017), show that this image, for weak cusp forms, is exactly the subspace orthogonal to all weakly holomorphic forms.
* **An application.** N. Diamantis and J. Pimm, [arXiv:2509.22607](https://arxiv.org/abs/2509.22607) (2025): summation formulas without a growth condition, among them one for the partition function.

## What is open

* The abstract of arXiv:2201.10193 says that the formulas "suggest possible arithmetic or geometric meaning" of these values. We found no theorem that gives it.
* We found no Euler product for these `L`-series, and no statement about the family of all McKay-Thompson series.

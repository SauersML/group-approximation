---
rg: 2
id: rational-monodromy-groups-are-amenable
kind: claim
title: "Question: is the iterated monodromy group of every post-critically finite rational function amenable? Open when the Julia set is the whole sphere"
distinct_from:
  contracting-group-that-is-not-amenable: "That answers the question for contracting groups in general. The group there, with its action, does not come from a rational function: its critical exponent is above 2."
  expanding-covering-with-nonamenable-monodromy-group: "That answers it for expanding coverings of compact metric spaces; the space there is not a sphere and not a manifold."
---

**OPEN.** Let `f` be a rational function of degree at least 2 on the Riemann sphere such that the orbits of all critical points are finite. Its *iterated monodromy group* is the group of all permutations of the backward orbit of a point that one gets by moving around loops that avoid these orbits. Is it amenable?

**Source.** Bartholdi, Grigorchuk and Nekrashevych, *From fractal groups to fractal sets* ([arXiv:math/0202001v4](https://arxiv.org/abs/math/0202001), p. 31), in a list of questions on iterated monodromy groups of rational functions: "Can any be non-amenable? or contain a free subgroup of rank >= 2?" The second half is answered: they contain no nonabelian free subgroup (Nekrashevych, [arXiv:0802.2554v1](https://arxiv.org/abs/0802.2554v1), Theorem 4.2).

**What is known.**

- Yes if the Julia set is not the whole sphere: Matte Bon, Nekrashevych and Zheng ([arXiv:2305.14545v4](https://arxiv.org/abs/2305.14545v4), p. 2), more generally for sub-hyperbolic functions. Polynomials were done before by Bartholdi, Kaimanovich and Nekrashevych ([arXiv:0802.2837v1](https://arxiv.org/abs/0802.2837v1), p. 3).
- Yes for some functions whose Julia set is the whole sphere: if `f` comes from multiplication by a number on a torus, divided by the symmetry `v -> -v`, the group contains `Z^2` with index 2 (Proposition 5.7 of the paper that asks the question). Other quotients of a torus give other finite extensions of `Z^2`, for example with index 4 for `(z^2-2)/z^2` (p. 31 there).
- For all other functions with the whole sphere as Julia set we know no answer. The graphs of the action on infinite backward orbits are recurrent for them too (Nekrashevych, Pilgrim and Thurston, [*On amenable iterated monodromy groups*](https://people.tamu.edu/~nekrash/Preprints/amenableimg.pdf), Theorem 7.1, a preprint on Nekrashevych's web page).

**Why it is still a question.** The theorem of Matte Bon, Nekrashevych and Zheng needs a limit space of conformal dimension less than 2, and the sphere has dimension 2. The contracting groups that are not amenable show that no argument can work for all contracting groups. `three-marked-letters-are-not-amenable` has groups that are not amenable with critical exponent as close to 2 as one likes. `multispinal-groups-need-not-be-amenable` has one with critical exponent less than 1.585. The exponent is only a lower bound for the dimension, so this does not decide what happens in dimension exactly 2.

**Our prediction.** Yes. `rational-monodromy-kernels-are-ergodic` gives a stronger statement on groups of motions of the hyperbolic plane that would imply it, the reasons for and against, and the smallest function on which one can test it.

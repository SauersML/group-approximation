---
rg: 2
id: torsion-groups-need-not-be-ulam-stable
kind: claim
title: "There is a finitely generated torsion group that is not Ulam stable: it has maps to the circle that are as close to multiplicative as one likes, but have distance at least one from every homomorphism"
distinct_from:
  torsion-free-tarski-monsters-with-many-quasimorphisms: "That group is not Ulam stable because it has real quasimorphisms. A torsion group has no unbounded quasimorphism, so here another reason is needed: infinitely many bounded classes that are divided by large integers in one central extension."
  torsion-group-with-large-second-bounded-cohomology: "That gives torsion groups with bounded classes that are not zero. Here infinitely many classes with rational values are made one after the other, and they are used to build almost homomorphisms to the circle."
---

A countable group `Λ` is *Ulam stable* if every map `ρ` from `Λ` to a unitary group `U(n)` for which `sup ‖ρ(xy) - ρ(x)ρ(y)‖` is small is uniformly close to a homomorphism to `U(n)`, in the operator norm and with bounds that do not depend on `n`. Amenable groups are Ulam stable (Kazhdan). Free groups are not.

**Two printed questions.** Both are in F. Fournier-Facio and B. Rangarajan, *Ulam stability of lamplighters and Thompson groups*, [arXiv:2301.03970](https://arxiv.org/abs/2301.03970) (Math. Ann.).

- Question 1.10: "Let Γ be a countable group without non-abelian free subgroups. Is Γ uniformly 𝔘-stable (with a linear estimate)? Or at least Ulam stable? In particular, are all countable torsion groups Ulam stable?"
- They describe an infinitely generated group without unbounded quasimorphisms that is not uniformly `U(1)`-stable, and add: "It would be interesting to produce a finitely generated example (which would necessarily be infinitely presented)."

**Theorem.** There are a finitely generated group `Λ` in which every element has finite order, and maps `ρ_1, ρ_2, …` from `Λ` to the circle `U(1)`, such that for every `j`

- `|ρ_j(xy) - ρ_j(x)ρ_j(y)| <= 1/j` for all `x, y ∈ Λ`;
- `sup_x |ρ_j(x) - ψ(x)| >= 1` for every homomorphism `ψ: Λ → U(1)`.

One can choose `Λ` such that it is mapped onto an infinite torsion quotient of any given non-elementary hyperbolic group.

**Answers.** So `Λ` is not Ulam stable, and the last part of Question 1.10 has the answer no. A torsion group has no free subgroup of rank two, so the answer to the first two parts is no, too. (For these two parts this was already clear before: Nilradical, an AI project of Aluna Rizzoli, gave on 12 December 2026 a group without free subgroups of rank two that has a nontrivial quasimorphism, see `nilradical-kourovka-21-48`, and such a group is not Ulam stable by a theorem of Burger, Ozawa and Thom.) And `Λ` is a finitely generated example of the kind that the authors ask for: every quasimorphism on a torsion group is bounded.

**Why this needs a new reason.** The usual obstruction to Ulam stability is a nontrivial quasimorphism (Burger, Ozawa and Thom, [arXiv:1010.0565](https://arxiv.org/abs/1010.0565)). A torsion group has none: a homogeneous quasimorphism is zero on every element of finite order. For finitely presented groups this is the only obstruction in dimension one (Glebsky, Lubotzky, Monod and Rangarajan, [arXiv:2301.00476](https://arxiv.org/abs/2301.00476), Corollary 1.0.10). So `Λ` is not finitely presented.

**The idea.** Let `c` be a bounded 2-cocycle on a group `G` whose values on `H_2(G; Z)` are rational. Then `G` has a central extension by the torsion group `Q/nZ` on which `c/n` is the defect of a function with values in `R/Z`. So this extension has a map to the circle with a defect of size `C/n`. It cannot be close to a homomorphism, because then the class of `c` would be zero. To do this in one finitely generated group for all `n`, one needs infinitely many cocycles `c^(1), c^(2), …` on one torsion group `G`. We build `G` as a limit of hyperbolic groups. Killing a power `t^m` of a suitable element `t` creates a new class in `H_2`, and a new bounded cocycle that is zero on everything that was there before. So the `j`-th cocycle does not see the first `j - 1` elements, and all the extensions together are an extension by the direct sum of groups `Q/n_jZ`, which is a torsion group. The cocycles survive all later steps by the theorem in `finitely-generated-torsion-group-in-monod-shalom-class`.

**What was known.** Glebsky, Lubotzky, Monod and Rangarajan (Proposition 1.0.6) show that `Γ` is uniformly `U(1)`-stable if and only if the nonzero elements in the image of `H_b^2(Γ; Z)` in `H_b^2(Γ; R)` have a norm that is bounded away from 0. We use this mechanism, and prove what we need of it. The infinitely generated example of Fournier-Facio and Rangarajan is a direct sum of lifts of Thompson's group `T`. These lifts are central extensions of `T` by finite cyclic groups, so to divide a class by `n` in a central extension is already their idea. New here are a torsion group with suitable classes, and one finitely generated group for all `n`. OpenAI, *Strong Ulam Stability Characterizes Amenability* ([preprint](https://github.com/openai/math/tree/main/preprints/Strong-Ulam-Stability-Characterizes-Amenability-October-5-2026), 5 October 2026), show that every group that is not amenable has almost representations on infinite-dimensional Hilbert spaces that are far from all representations. They point out that infinite dimension is essential there. Here the dimension is one.

**Search.** 16 December 2026: the arXiv listings (Ulam stability, uniform stability, almost representations, bounded cohomology, each also with torsion or periodic groups), Zenodo, three web searches, the titles of OpenAI's preprints and the text of the one on strong Ulam stability, the results of Nilradical, the Kourovka Notebook of December 2026, and this repository. We found no earlier answer to the question on torsion groups, and no earlier finitely generated example of the second kind.

**Status.** Proved in `torsion-groups-need-not-be-ulam-stable-pf`. One fresh AI agent of the project was asked to find an error. It read the proof line by line, by hand, and compared the two printed questions and the definition of stability with the TeX source. It found no wrong step and no gap. Its small points were repaired afterwards, and these repairs were not read again. It did not check the priority claims. No human expert has read it, and it is not formalized.

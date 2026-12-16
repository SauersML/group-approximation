# The character kernel in Kochloukova's even Artin group on four vertices is finitely generated

**The Σ¹-conjecture for Artin groups is false, already for an example in Kochloukova's paper of 2020.** The
paper, quoted below, gives an even Artin group on four vertices and a character χ, says that the
conjecture predicts that Ker(χ) is not finitely generated, and leaves open whether this is so. Here it is proved, and checked in
Lean, that Ker(χ) **is** finitely generated (`kochloukova_kernel_fg`). The kernel is also finitely
generated if the label 6 in the example is replaced by 2q, for every odd q
(`kochloukova_kernel_fg_of_odd`). For every odd q ≥ 3 this contradicts the conjecture; for
q = 1 the conjecture itself says that the kernel is finitely generated. The step from the kernel to the
conjecture is a theorem of Bieri, Neumann and Strebel; it is not formalized here.

The invariant Σ¹(G) of Bieri, Neumann and Strebel, for a finitely generated group G, decides which
kernels of characters of G are finitely generated. The conjecture describes it for Artin groups through
the defining graph.

## The question

D. H. Kochloukova, *On the Bieri-Neumann-Strebel-Renz Σ¹-invariant of even Artin groups*,
arXiv:2009.14269v1, Section 7, example 1, p. 13; Pacific J. Math. 312 (2021), 149-169:

> Let Γ be a graph with vertices V ∪ W, where V = {v, s}, W = {u, w}, all vertices are linked by an
> edge and 2m_{xy} denotes the label of the edge that links x and y. We set m_{v,s} = m_{u,w} = 1,
> m_{u,v} = m_{v,w} = m_{w,s} = 2, m_{s,u} = 3. Consider the character χ : G = G_Γ → ℝ that sends V to
> 1 and W to -1. Let χ̄ be the character of G/G'' induced by χ and χ₀ be the character of G/G' induced
> by χ. We will show that Ker(χ̄) is finitely generated though the Σ¹-Conjecture for Artin groups
> predicts that [χ], [-χ] ∉ Σ¹(G), hence if this prediction holds Ker(χ) is not finitely generated but
> we do not know whether this is the case. Justifying this by concrete calculation is surprisingly
> hard.

The conjecture is printed as Conjectures 1.1 and 2.16 of M. Escartín-Ferrer, *On the Σ¹ and
Σ²-invariants of Artin groups*, arXiv:2501.08692v3, and is credited there to K. Almeida, J. Group Theory
21 (2018), 189-228. (The paper has appeared in J. Pure Appl. Algebra 230 (2026), 108209,
[doi:10.1016/j.jpaa.2026.108209](https://doi.org/10.1016/j.jpaa.2026.108209); we read the arXiv version.)
Kochloukova's paper, p. 2, says that Almeida and Kochloukova suggested it, inspired by results of Meier, in Forum Math. 27
(2015), 2901-2925. Escartín-Ferrer's paper lists the families for which it is proved. No earlier answer to the
question was found in searches of arXiv, Zenodo, OpenAlex, zbMATH, papers citing the sources, the web
and the Palomar registry on 15 and 16 December 2026. MathSciNet and Google Scholar were not searched.
The full text of K. Almeida and D. Kochloukova, Comm. Algebra 43 (2015), 702-718, was not available to us,
and neither was K. Almeida and F. F. Lima, Arch. Math. 116 (2021), 131-139
([doi:10.1007/s00013-020-01530-8](https://doi.org/10.1007/s00013-020-01530-8)).

K. Almeida and L. Mendonça, arXiv:2512.16039v1 (17 December 2025), Section 6.2, still speak of "an ongoing
general conjecture for Artin groups". E. Hartmann, *Computer-assisted methods in Σ-theory*,
arXiv:2407.09264v4 (J. Algebra 715 (2027), 62-93), gives a general procedure that can confirm that a character lies in a Σ-invariant,
and names certain Artin groups only as a class of examples in mind; the present group is not treated
there. Two known families do not contain the example. Theorem A of Kochloukova's paper asks that every
closed reduced path with all labels greater than 2 has odd length; here u, v, w, s is such a path of
length 4. Theorem 1.3 of M. Escartín-Ferrer and C. Martínez-Pérez, arXiv:2309.03091, asks for one prime
that divides half of every even label greater than 2; here these halves are 2, 2, 2 and 3.

There is no conflict with the theorem of arXiv:2501.08692v3 that the conjecture holds for balanced Artin
groups, because the present group is not balanced. A balanced graph has a colouring of its edges in which
the halves of the labels of each colour have a common prime divisor and every closed path of even length
contains exactly two or zero edges of each colour. Here the edges with label greater than 2 form the
4-cycle u, v, w, s with halves 2, 2, 2 and 3. The edge with half 3 has a colour of its own, which occurs
once on this cycle.

## The statement

[`Sigma1Artin/Challenge.lean`](Sigma1Artin/Challenge.lean) states the result using only
Mathlib and the definitions in that file. `EvenArtinGroup m` has one generator for each vertex and the
relation `(x y)^m(x,y) = (y x)^m(x,y)` for every two different vertices, which is the Artin relation for
the label `2 m(x,y)`. `halfLabel 3` gives the numbers of the example. `kochloukova_kernel_fg` says that
this group has a character to the real numbers with the value 1 on `v`, `s` and -1 on `u`, `w`, and that
its kernel is finitely generated. A character is determined by its values on the generators, so this is
the character of the example. `kochloukova_kernel_fg_of_odd` says the same with the label 6 replaced by
`2q` for any odd `q`; the paper does not ask this.

Not formalized: Σ-invariants, and the consequence that the Σ¹-conjecture for Artin groups is false. The
consequence follows from the theorem of Bieri, Neumann and Strebel that the kernel of a character with
image ℤ is finitely generated only if [χ] and [-χ] both lie in Σ¹(G).

## The proof

Write a, b, c, e for s, v, w, u, put p = ab⁻¹, and let H be the subgroup generated by p, ae and ac.
All three lie in Ker(χ).

1. *An algebraic step* (`mem_of_squares`). Let p, u, (Xu)², (p⁻¹X)², (p⁻¹Xu)² and X^q lie in H with q odd.
   Then XuX, Xp⁻¹X and Xup⁻¹X lie in H. So XuX⁻¹ = (Xup⁻¹X)(Xp⁻¹X)⁻¹ lies in H, and so does
   X² = (XuX⁻¹)⁻¹(XuX). As q is odd, X lies in H.
2. *The element a normalizes H* (`conj_up_mem`, `conj_down_mem`). It commutes with p. The relations of
   the group say exactly that step 1 applies to X = a(ae)a⁻¹ and to X = (ea)⁻¹, and the relation ce = ec
   then takes care of a(ac)a⁻¹ and ca.
3. *H is the kernel* (`ker_eq_closure`). Since b = p⁻¹a, c = a⁻¹(ac) and e = a⁻¹(ae), the group is H⟨a⟩.
   Since H lies in Ker(χ) and χ(a) = 1, H = Ker(χ).

## Checking it

`comparator-sigma1-artin.json` names the compared theorems. The workflow `Palomar package` builds the
package and prints the axioms of the compared theorems; only `propext`, `Classical.choice` and
`Quot.sound` are allowed. Then every proof was checked a second time in Lean's kernel, with `leanchecker`
on the modules `Solution` and `ModelTests`; Mathlib was not checked again. This passed in run 49861688224
on commit ce10962dd0de. The workflow runs the complete Palomar preflight only when the commit message
asks for it. `Sigma1Artin/ModelTests.lean` tries the definitions on known examples and is not part of the
statement.

## How it was made

Claude (Anthropic), run as Claude Code agents under the author's direction, found the argument and wrote
the Lean proof and all text. An earlier proof by Novikov homology, also found by Claude, was committed to
the main branch of this repository on 19 September 2026. A separate agent compared the statement with the TeX source of the paper,
and another one, given only the statement and the written proof, checked the proof line by line.
No human expert has reviewed this work.

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).

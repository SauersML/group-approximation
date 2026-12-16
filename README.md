# The character kernel in Kochloukova's even Artin group on four vertices is finitely generated

AI agents, directed by Sauers, found the proof and wrote the Lean code and this text. No human expert has reviewed it.

**The Σ¹-conjecture for Artin groups, as printed in arXiv:2501.08692v3, Conjecture 1.1, is false, already for an
example in Kochloukova's paper of 2020.** That paper, quoted below, gives an even Artin group on four vertices and a character χ, says that the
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
On 16 December an AI agent that had not searched for this question before repeated the search: works that cite nine papers on
Σ¹ of Artin groups (68 records, the newest of 23 November 2026), DataCite, all 2,902 results of the Palomar registry, and the
web. It found no earlier answer either. arXiv's own search was asked
again that day at 19:55 UTC, with sixteen queries on Artin groups and on Σ-invariants, newest papers first; by their titles, and in
two cases by the abstract, none of the papers since 15 September 2026 treats the question.
The full text of K. Almeida and D. Kochloukova, Comm. Algebra 43 (2015), 702-718, was not available to us,
and neither was K. Almeida and F. F. Lima, Arch. Math. 116 (2021), 131-139
([doi:10.1007/s00013-020-01530-8](https://doi.org/10.1007/s00013-020-01530-8)). Both prove the conjecture for the groups
that they treat, according to arXiv:2501.08692v3, Theorem 2.17(4), and to the abstract of the second, so neither can contain a
counterexample. The thesis of M. Escartín-Ferrer, Zaragoza 2026 (zaguan.unizar.es/record/181056, p. 85), says of the
conjecture for Artin groups, in all degrees, that a general solution remains open. The thesis is a scan; it was searched by words, and only its
parts on Σ¹ were read.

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

## What this builds on

The group, the character and the question are Kochloukova's. Added here is the answer, for this group and
for its variants with an odd q. It stands on the following work of others.

**The invariant.** R. Bieri, W. D. Neumann and R. Strebel, *A geometric invariant of discrete groups*,
Invent. Math. 90 (1987), 451-477, defined Σ¹(G) and proved that it decides which normal subgroups of G
with abelian quotient are finitely generated. This theorem carries our result on the kernel over to the
conjecture. For Artin groups the sign of a character does not matter, Σ¹(G) = -Σ¹(G): this is due to Almeida and Kochloukova
(Lemma 2.6 a) in Kochloukova's paper). The idea began with Bieri and Strebel for metabelian groups, Proc. London Math. Soc. (3) 41
(1980), 439-464. The higher invariants are due to Bieri and B. Renz, Comment. Math. Helv. 63 (1988),
464-497, and to Renz's thesis, Frankfurt 1988.

**Artin groups and the living subgraph.** J. Meier, *Geometric invariants for Artin groups*, Proc.
London Math. Soc. (3) 74 (1997), 151-173, showed how to read off Σ¹ from the defining graph: if the
living subgraph of a character is connected and dominant, the character lies in Σ¹. The same paper
proves a weaker form of the converse; the conjecture says that the full converse is true. Σ¹ of
right-angled Artin groups was found by J. Meier and L. VanWyk, Proc. London Math. Soc. (3) 71 (1995),
263-280, and all their Σ-invariants by J. Meier, H. Meinert and L. VanWyk, Comment. Math. Helv. 73
(1998), 22-44. The same three authors studied the Σ-invariants of Artin groups in Topology Appl. 110
(2001), 71-81. For trees the conjecture is a theorem; Kochloukova's paper cites
Meier (1997) for it, and Escartín-Ferrer's cites Meier, Meinert and VanWyk (2001).

**The conjecture.** K. Almeida and D. Kochloukova, Forum Math. 27 (2015), 2901-2925, suggested it,
according to Kochloukova's paper, and proved it for connected graphs of circuit rank 1. They also proved
it for a family of Artin groups on the complete graph with four vertices, the graph of the present
example, under restrictions on the labels: Comm. Algebra 43 (2015), 702-718. Almeida proved it for a
family of minimal graphs of arbitrary circuit rank, J. Group Theory 20 (2017), 793-806
(arXiv:1605.00271), and for circuit rank 2, J. Group Theory 21 (2018), 189-228. Escartín-Ferrer credits
the last paper with stating the conjecture explicitly. The abstract of Almeida's thesis (Unicamp, 21 June 2012) already
states the conjecture, before both papers: that the sufficient condition is also necessary. Almeida and F. F. Lima, Arch. Math. 116 (2021), 131-139, proved
that the class of Artin groups for which the conjecture holds is closed under finite graph products.

**The example.** Kochloukova proved the conjecture for all even Artin groups in which every closed
reduced path with all labels greater than 2 has odd length, and then gave the group treated here, which
lies outside that family. The same paper shows that the kernel of the character induced on G/G'' is
finitely generated, and says that the conjecture predicts the opposite for G. The theorem proved here
says that the kernel is finitely generated in G itself.
That the obstruction disappears here is Kochloukova's observation for G/G'': the four elements 1 + uv,
1 + su + (su)², 1 + vw and 1 + sw together generate the whole group ring of G/G' as an ideal. Steps 1
and 2 of the proof below work with the same four edges in G itself: the three edges with label 4 show
that the square of an element X lies in a subgroup, the edge with label 6
that its cube does. All four edges are needed: if one of them is left out, the graph has circuit rank 2, the conjecture holds by
Almeida's theorem of 2018, and the kernel is not finitely generated. (These two comparisons are ours.) It is also not enough that 2 and 3
have no common divisor: the example without the edges uv and ws is treated by Escartín-Ferrer and Martínez-Pérez,
arXiv:2309.03091v2, Examples 6.13 (2), and the kernel there is not finitely generated.

**Where the conjecture is true.** M. Escartín-Ferrer and C. Martínez-Pérez, arXiv:2309.03091, proved it
whenever one prime divides half of every even label greater than 2. Escartín-Ferrer, arXiv:2501.08692,
proved it for balanced Artin groups, and deduced from this Kochloukova's theorem and the case of
coherent Artin groups.
These theorems show how much depends on the label 6: with the label 4 in its place the prime 2 divides
all halves, and the conjecture is true.

**The first proof.** Our first proof, of 19 September 2026, used Novikov homology. S. P. Novikov
introduced it in *Multivalued functions and functionals. An analogue of the Morse theory*, Dokl. Akad.
Nauk SSSR 260 (1981), 31-35. J.-C. Sikorav's thesis (Orsay, 1987) described Σ¹ by the vanishing of this
homology. We used the criterion in the form printed by A. Suciu, arXiv:2010.07499; Math. Ann. 380
(2021), 1427-1463. That the homology comes down to an ideal generated by one sum for each edge taken away is Kochloukova's
method over the commutative ring of G/G', and Escartín-Ferrer's over group rings of finite abelian quotients. The proof formalized here does not need it.

**The proof given here.** AI agents found it. It uses only the relations of the group. For steps 1 and 2 we
know no printed argument; the nearest is Kochloukova's observation above. Step 3 is
standard: a subgroup of the kernel that is normalized by an element of value 1, and generates the group
together with this element, is the whole kernel. It is the simplest
situation in R. Strebel, *Notes on the Sigma invariants*, arXiv:1204.0214v2, Proposition A3.4: there the kernel is the union of the
subgroups tˡHt⁻ˡ for a finitely generated subgroup H, and here all of them are equal to H. The formal proof rests on Lean 4 and on Mathlib, the
work of its community.

We read the papers of Kochloukova, Escartín-Ferrer, Escartín-Ferrer and Martínez-Pérez, and Suciu,
Almeida's paper on minimal graphs, Almeida and Mendonça, Hartmann, and Strebel's notes, in their arXiv versions, in the parts that matter here. Of Meier's
paper of 1997, of Almeida's thesis and of the paper of Almeida and Lima we read the abstract. The other works are described as these papers describe them.
We claim no approval by anybody cited here.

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

AI agents, directed by Sauers, found the argument and wrote the Lean proof and all text, this file included.
The AI systems used are not named here. An earlier proof by Novikov homology, also found by AI agents, was committed to
the main branch of this repository on 19 September 2026. A separate AI agent compared the statement with the TeX source of the paper,
and another one, given only the statement and the written proof, checked the proof line by line.
No human expert has reviewed this work.

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).

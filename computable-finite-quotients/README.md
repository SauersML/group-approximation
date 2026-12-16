# Finite quotients that no program can compute, in a product of two free groups

Take a finite list of elements of a group `G` that generate it, and for each of them an element of a finite
group `F`. Does this assignment extend to a homomorphism `G → F`? If `G` is finitely presented, a program can
decide this: it checks the relations. This package proves in Lean that there is a finitely generated subgroup
`P` of `F₂ × F₂`, the product of two free groups of rank two, for which no program decides it. So the same holds
for a finitely generated group of invertible rational matrices of size four.

## What this builds on

* **The questions and the definition.** Computable finite quotients were defined and studied by Emmanuel Rauzy
  (arXiv:2002.02541). Problem 19 is Rauzy's, and Problem 6 is by Ruiwen Dong and Emmanuel Rauzy
  (arXiv:2609.15378). That finitely presented groups have the property goes back to J. C. C. McKinsey (J. Symbolic
  Logic 8, 1943) and, for groups, to A. I. Mal'cev, V. H. Dyson and A. Mostowski; this is told in Rauzy's
  introduction.
* **Subgroups of `F₂ × F₂` from a finitely presented group.** The list consists of pairs `(y, y)` for the generators
  `y` of a finitely presented group, pairs `(r, 1)` for its relators, and one more pair. This is the construction of
  K. A. Mihailova (Mat. Sb. 70 (112), 1966, 241–251). Dong and Rauzy use it for the first two theorems of their
  paper, and a fibre product construction of M. R. Bridson and H. Wilton for the third.
* **Cards on a circle.** Rauzy's Theorem 2 is proved with doubles of the lamplighter group, by a method of V. H.
  Dyson (J. Austral. Math. Soc. 17, 1974, 414–425). Our auxiliary group and our finite groups are of a similar kind:
  one element moves along a line or a circle, and another one acts at chosen places only.
* **HNN extensions** are due to G. Higman, B. H. Neumann and H. Neumann (J. London Math. Soc. 24, 1949, 247–254).
  The lemma on reduced words, used in steps 2 and 3, is J. L. Britton's (Ann. of Math. 77, 1963, 16–32).
* **The finitely presented group around the auxiliary group.** That it exists is a case of the embedding theorem of
  G. Higman (Proc. Roy. Soc. London A 262, 1961, 455–475). To let stable letters do the commands of a machine is the
  classical way to finitely presented groups with unsolvable word problem, by P. S. Novikov, W. W. Boone and
  Britton. To write the configurations as integers, so that commands become affine maps, is the idea of the modular
  machines of S. Aanderaa and D. E. Cohen (*Word Problems II*, North-Holland, 1980), who also used them for
  Higman's theorem. Our tower is a variant of this and not a new method.
* **The free group of matrices** in step 7 is I. N. Sanov's (Doklady Akad. Nauk SSSR 57, 1947, 657–659).
* **Computability.** The halting problem is A. M. Turing's, and the normal form for recursively enumerable sets is
  S. C. Kleene's. In Mathlib the theory of partial recursive functions and the compiler to stack machines are by
  Mario Carneiro, and HNN extensions with Britton's lemma are by Chris Hughes.
* **Lean 4 and Mathlib,** with the work of all their contributors.

With Higman's embedding theorem (1961) and Mihailova's construction (1966) as given, both questions are answered in
about one page.

Of the works named in this section we opened only the two papers that ask the questions. The others are cited from the
reference lists of these papers and from excerpts of surveys. We claim no approval by anybody cited here.

## The questions

**Asked in 2020 and in 2026.** Problem 19 stands in version 2 of Rauzy's paper, dated 2 November 2020. The arXiv number
says that version 1 is from February 2020; we did not open it. Problem 6 stands in version 1 of the paper of Dong and
Rauzy, dated 14 September 2026.

Rauzy's thesis (Paris, 2022) repeats the question of 2020 as Problems 3.2.4 and 6.2.2. Its Problem 6.2.4 begins:
"Prove that finitely generated linear groups have CFQ." The group here shows that this cannot be proved.

E. Rauzy, *Computability of finite quotients of finitely generated groups*, J. Group Theory 25 (2022), 217–246,
arXiv:2002.02541v2, page 2:

> Definition 1. A finitely generated group G, together with a generating set S, is said to have Computable
> Finite Quotients (CFQ) if there is an algorithm that, given a pair (F, f), where F is a finite group (given by
> a finite presentation) and f is a function from S to F, determines whether the function f extends to a group
> morphism, that is whether there exists a group homomorphism f̂ : G → F such that for any s in S, f(s) = f̂(s).

and page 10:

> Problem 19. Find a finitely presented residually finite group with a finitely generated subgroup that does not
> have CFQ.

R. Dong and E. Rauzy, *Torsion-freeness problem for matrix groups*, arXiv:2609.15378v1, page 6:

> A group G with generating family S has computable marked finite quotients if there is an algorithm which, on
> input a finite group F and a function f from S to F, decides whether or not f can be extended to a group
> homomorphism. This property is in fact independent of the choice of S [22].

and page 2:

> Problem 6. Is there a finitely generated linear group with non-computable marked finite quotients?

## Earlier work

On 16 December 2026 there were two searches by different AI agents. The first one made nine web searches (arXiv,
journals, Zenodo; mostly excerpts) and looked at the later papers of Rauzy on arXiv (2111.01179, 2111.01190,
2508.11973, 2605.30138v2). The second one started from the printed questions alone. It looked through the papers that
cite the two sources, Rauzy's thesis, DataCite with Zenodo, arXiv abstracts and public repositories. We found no
earlier answer to either question. MathOverflow, MathSciNet and Google Scholar were not searched, and the journal text
of 2022 was not opened. Searches can miss work, and no claim of priority is made. The nearest results are:

* Zirun Nie, *Finite quotient recognition in subgroups of one residually finite group*, version 1.0, 9 December 2026,
  <https://ghoulrabbit.github.io/finite-quotients-subgroup-spectrum/>: a residually finite group with computable
  finite quotients has finitely generated subgroups without them. This answers Problem 6.2.1 of Rauzy's thesis, and it
  was public a week before our first proof. The large group there is not finitely presented. The paper says that Problem
  19 needs a different argument and that it makes no assertion about linear groups in general.
* Rauzy, Theorem 2: there is a finitely generated residually finite group with solvable word problem that has
  uncomputable finite quotients. The group is not shown to lie in a finitely presented residually finite group;
  this is what Problem 19 asks for.
* Dong and Rauzy, Theorem 3: no single algorithm works for all finitely generated groups of integer matrices at
  once. Problem 6 asks for one group for which there is no algorithm.

## The statement

[`ComputableFiniteQuotients/Challenge.lean`](ComputableFiniteQuotients/Challenge.lean) states the result using only
Mathlib and the definitions in that file. The theorem has two parts.

1. The group `F₂ × F₂` is finitely presented and residually finite. It has a finitely generated subgroup `P` such
   that, for every finite family that generates `P`, there is no algorithm as in Definition 1.
2. There is a finitely generated subgroup `P` of `GL(4, ℚ)` such that, for every finite family that generates `P`,
   there is no such algorithm, whether the finite group is given by a finite presentation, by its multiplication
   table, or by its table together with values of `f` that generate it.

How the Lean text and the printed text differ:

* An algorithm is a partial recursive function in Mathlib's sense. On every input that describes a finite group
  it has to stop with the right answer. On other inputs it may give any answer or run for ever.
* The statement denies the property for every finite generating family. That the property does not depend on the
  family is printed in both papers. It is not part of the statement.
* The sentence in Section 5 of the second paper does not say how the finite group is given, so all three ways are
  denied. Definition 1 does not say how the values of `f` are given; here they are words in the generators.
* "Linear" is stronger here than in Problem 6: the group consists of rational matrices of size four.
* Problem 19 says "Find". The group `F₂ × F₂` is explicit. Of the subgroup only the existence is stated.

## The proof

"Program `j` stops" means that it stops on the input `0`.

1. **Cards on a circle** (`Cards.lean`). Put three cards at each of `2^(j+1)` places on a circle. Let `τ` exchange
   two cards at place `0`, let `σ` turn the circle by one place, and let `ρ` turn the three cards at place `2^j`.
   Then `ρ` commutes with `σ^t τ σ^(-t)` exactly if `t` is not `2^j` modulo `2^(j+1)`. Among the powers `t = 2^i`
   only `i = j` is excluded.
2. **One list** (`Marking.lean`). Let `T` be the set of all `2^i` such that program `i` stops, and let `S` be the
   group with generators `a, b, c` in which `c` commutes with `b^t a b^(-t)` for all `t` in `T`. Suppose that `S`
   lies in a finitely presented group `W`. Then there is a finite list in `F₂ × F₂`, and words in `τ, σ, ρ`, such
   that the choice given by these words extends to a homomorphism exactly if `ρ` commutes with `σ^t τ σ^(-t)` for
   all `t` in `T`. The proof uses HNN extensions and Britton's lemma.
3. **The group `W`** (`Base.lean`, `Tower.lean`, `Steps.lean`, `Machine.lean`). Mathlib compiles a program to a
   machine with four stacks. The contents of the stacks are written as integers, and a configuration of the
   machine becomes a letter of a free group. Finitely many stable letters, one after the other, move these letters
   as the commands of the machine do. This gives a finitely presented group that contains `S`. The result is a
   case of Higman's embedding theorem; the general theorem is not used.
4. **A program would solve the halting problem** (`Program.lean`). By steps 1 to 3 the choice for `j` extends
   exactly if program `j` does not stop, and the choice can be computed from `j`.
5. **From permutations to tables and presentations** (`Tables.lean`, `Answers.lean`). A program computes the
   multiplication table of the group that the chosen permutations generate, and a presentation from the table.
6. **Every generating family** (`Answers.lean`). An algorithm for one finite generating family of `P` gives one
   for every other.
7. **Matrices** (`Matrices.lean`). The matrices `(1 2; 0 1)` and `(1 0; 2 1)` generate a free group. Two such
   groups in diagonal blocks give `F₂ × F₂` inside the matrices of size four.

## Checking it

`comparator-computable-finite-quotients.json` names the compared theorem. The workflow
`Palomar package` builds the package, prints the axioms of the compared theorem
(only `propext`, `Classical.choice` and `Quot.sound` are allowed) and, when the commit message asks for it, runs the
complete Palomar preflight. `ComputableFiniteQuotients/ModelTests.lean` tries every definition on
known examples and is not part of the statement.

## How it was made

AI agents, directed by Sauers, found the argument and wrote the Lean proof and all text, this file included. The AI
systems used are not named here. The theorem had two earlier proofs in the repository
[SauersML/group-approximation](https://github.com/SauersML/group-approximation), one of them through second
cohomology. The proof given here is a shorter one, and the repository has a Lean version of it that uses a formal
proof of Higman's embedding theorem. Step 3 replaces that theorem and was written for this package. Separate AI
agents checked the written proof and compared the formal statement with the two papers. No human expert has
reviewed this work.

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).

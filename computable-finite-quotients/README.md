# Finite quotients that no program can compute, in a product of two free groups

There is one fixed finitely generated subgroup of `F₂ × F₂`, the product of two free groups of rank two, for which no
program decides the finite quotients. The program is given a finite group `F` and an element of `F` for each generator,
and it has to say whether this assignment extends to a homomorphism. For a finitely presented group this is easy: one
checks the relations.

## The questions

A finitely generated group has *computable finite quotients* (CFQ) if some algorithm decides, for every finite group `F`
and every assignment of elements of `F` to the generators, whether the assignment extends to a homomorphism.

* **Emmanuel Rauzy, 2020** ([Computability of finite quotients of finitely generated groups](https://arxiv.org/abs/2002.02541),
  Problem 19): "Find a finitely presented residually finite group with a finitely generated subgroup that does not have
  CFQ."
* **Ruiwen Dong and Emmanuel Rauzy, 2026** ([Torsion-freeness problem for matrix groups](https://arxiv.org/abs/2609.15378),
  Problem 6): "Is there a finitely generated linear group with non-computable marked finite quotients?"

Rauzy's thesis (Paris, 2022) repeats the question of 2020 as Problems 3.2.4 and 6.2.2. Its Problem 6.2.4 begins: "Prove
that finitely generated linear groups have CFQ."

## The answer

The group `F₂ × F₂` answers the question of 2020. It consists of matrices, so the answer to the question of 2026 is yes,
and the sentence in the thesis cannot be proved.

What makes this interesting is how tame the group is. A program can multiply its elements and compare them, and any two
different elements stay different in some finite quotient. Still no program can say which assignments of the generators
to elements of a finite group are homomorphisms.

The theorem has two parts.

1. `F₂ × F₂` is finitely presented and residually finite. It has a finitely generated subgroup `P` such that, for every
   finite family that generates `P`, there is no algorithm, where the finite group is given by a finite presentation.
2. There is a finitely generated subgroup `P` of `GL(4, ℚ)` such that, for every finite family that generates `P`, there
   is no algorithm, whether the finite group is given by a finite presentation, by its multiplication table, or by its
   table together with elements that generate it.

An algorithm is a partial recursive function. It has to stop with the right answer on every input that describes a finite
group; on other inputs it may do anything.

## The idea of the proof

Put three cards at each of `2^(j+1)` places on a circle. Let `τ` exchange two cards at place `0`, let `σ` turn the circle
by one place, and let `ρ` turn the three cards at place `2^j`. Then `ρ` commutes with `σ^t τ σ^(-t)` exactly if `t` is not
`2^j` modulo `2^(j+1)`. Among the powers `t = 2^i` only `i = j` is excluded.

1. Let `S` be the group with generators `a, b, c` in which `c` commutes with `b^t a b^(-t)` for each `t = 2^i` such that
   program `i` stops. By the remark on cards, `a ↦ τ`, `b ↦ σ`, `c ↦ ρ` extends to a homomorphism of `S` exactly if
   program `j` does not stop.
2. The group `S` lies in a finitely presented group `W`. A machine with four stacks lists the programs that stop. Its
   configurations are written as integers and become letters of a free group, and finitely many stable letters move these
   letters as the commands of the machine do.
3. From `W` one gets a finite list of elements of `F₂ × F₂`: pairs `(y, y)` for generators, pairs `(r, 1)` for relators,
   and one more pair. By Britton's lemma, a certain assignment of permutations to this list extends to a homomorphism
   exactly if program `j` does not stop.
4. The assignment can be computed from `j`. So an algorithm for the finite quotients would solve the halting problem.
5. An algorithm for one generating family gives one for every other, and an algorithm for presentations gives one for
   tables, since a presentation can be computed from a table. The matrices `(1 2; 0 1)` and `(1 0; 2 1)` generate a free
   group, and two diagonal blocks give `F₂ × F₂`.

## What this builds on

The result is about one page away from two classical theorems, the embedding theorem of
[Higman (1961)](https://doi.org/10.1098/rspa.1961.0132) and the construction of
[Mihailova (1966)](https://mathnet.ru/eng/sm4223).

* **What was known.** Rauzy (Theorem 2) has a residually finite group with solvable word problem and without CFQ; whether
  it lies in a finitely presented residually finite group is not said. Dong and Rauzy (Theorem 3) show that no single
  algorithm works for all finitely generated groups of integer matrices.
  [Zirun Nie (9 December 2026)](https://ghoulrabbit.github.io/finite-quotients-subgroup-spectrum/) has a residually finite
  group with CFQ and finitely generated subgroups without. This was public before our proof and answers Problem 6.2.1 of
  the thesis. The large group there is not finitely presented, and linear groups are left open.
* **What is added.** One subgroup of `F₂ × F₂` that settles both questions, and a direct proof of the case of Higman's
  theorem that it needs.
* **Finitely presented groups have CFQ:** J. C. C. McKinsey (1943), and for groups A. I. Mal'cev, V. H. Dyson and
  A. Mostowski, as told by Rauzy.
* **The list in `F₂ × F₂`** is Mihailova's construction. **The cards** are similar to the lamplighter groups that Rauzy
  uses, by a method of Dyson (1974).
* **HNN extensions** are due to [Higman, B. H. Neumann and H. Neumann (1949)](https://doi.org/10.1112/jlms/s1-24.4.247),
  the lemma on reduced words to [Britton (1963)](https://doi.org/10.2307/1970200).
* **Machines as stable letters** are the classical way of P. S. Novikov, W. W. Boone and Britton. Configurations as
  integers are the idea of the modular machines of S. Aanderaa and D. E. Cohen (1980), who also proved Higman's theorem
  with them.
* **The free group of matrices** is I. N. Sanov's (1947), the halting problem A. M. Turing's, the normal form
  S. C. Kleene's.
* **Lean 4 and Mathlib,** in particular Mario Carneiro's partial recursive functions with their compiler to stack machines,
  and Chris Hughes's HNN extensions.

We opened the two papers with the questions, the thesis and Nie's paper. The other works are cited from reference lists and
surveys. We claim no approval by anybody cited here.

## Theorems that others can use

* `isFinitelyPresented_hnnExtension`. Let `φ` be an isomorphism between subgroups `A` and `B` of a finitely presented group
  `G`, and let `A` be finitely generated. Then the HNN extension of `G` by `φ` is finitely presented.
* `closure_inf_range`. Let `t` be the stable letter of an HNN extension of `G` that conjugates `A` to `B` by `φ`, and let `Z`
  be a subgroup of `G` such that `φ` maps `Z ∩ A` into `Z` and `φ⁻¹` maps `Z ∩ B` into `Z`. Then `⟨Z, t⟩ ∩ G = Z`.
* `exists_overgroup_of_rePred`. Let `U` be a recursively enumerable set of powers of two. The group with generators
  `a, b, c` in which `c` commutes with `b^t a b^(-t)` for all `t` in `U` embeds in a finitely presented group.
* `ByMarkedTables.of_generators`. Let two finite families generate the same group. If the finite quotients are computable for
  one of them, where a finite group is given by its table and by elements that generate it, then also for the other.

## Scope

The theorem is about assignments of given generators; it does not say that the list of all finite quotients of `P`, without
generators, cannot be computed. The subgroup is shown to exist and is not written down.

## How it was made

Found and formalized by AI agents, directed by Sauers; they wrote all text, this file included. The AI systems used are not
named here. No human expert has reviewed this work.

Released under the Apache License 2.0.

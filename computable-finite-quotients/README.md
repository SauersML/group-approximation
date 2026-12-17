# Finite quotients that no program can compute, in a product of two free groups

## The questions

A finitely generated group has *computable finite quotients* (CFQ) if some algorithm decides, for every finite group `F`
and every assignment of elements of `F` to the generators, whether the assignment extends to a homomorphism. Every
finitely presented group has CFQ: one checks the relations.

* **Emmanuel Rauzy, 2020** ([Computability of finite quotients of finitely generated groups](https://arxiv.org/abs/2002.02541),
  Problem 19): "Find a finitely presented residually finite group with a finitely generated subgroup that does not have
  CFQ."
* **Ruiwen Dong and Emmanuel Rauzy, 2026** ([Torsion-freeness problem for matrix groups](https://arxiv.org/abs/2609.15378),
  Problem 6): "Is there a finitely generated linear group with non-computable marked finite quotients?"

Rauzy's thesis (Paris, 2022) repeats the question of 2020 as Problems 3.2.4 and 6.2.2. Its Problem 6.2.4 begins: "Prove
that finitely generated linear groups have CFQ."

## The answer

The product `F₂ × F₂` of two free groups of rank two has a finitely generated subgroup without CFQ. Since `F₂ × F₂`
embeds in `SL(4, ℤ)`, there is also such a group of integer matrices.

What makes this interesting is how tame such a subgroup is. A program can multiply its elements and compare them, and any
two different elements stay different in some finite quotient. Still no program can say which assignments of the
generators to elements of a finite group extend to homomorphisms.

**Theorem.**

1. `F₂ × F₂` is finitely presented and residually finite, and it has a finitely generated subgroup `P` without CFQ.
2. `SL(4, ℤ)` has a finitely generated subgroup `P` without CFQ.

In both parts there is no algorithm for any finite family that generates `P`, whether the finite group is given by a
finite presentation, by its multiplication table, or by its table together with elements that generate it. An algorithm
is a partial recursive function. It has to stop with the right answer on every input that describes a finite group; on
other inputs it may do anything.

Lean checks the whole proof from its three standard axioms. No other theorem is assumed.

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
3. One more stable letter `s` gives a finitely presented group `E` that contains `W`. From `E` one gets a finite list in
   `F₂ × F₂`: pairs `(y, y)` for generators, pairs `(r, 1)` for relators, and `(δ, 1)` with `δ = s c s⁻¹ c⁻¹`. Assign `ρ`
   to the last pair, and to the others the values of a homomorphism of `E` at their second entries. If program `j` stops,
   this does not extend, since `δ` commutes with an element whose image does not commute with `ρ`. If it does not stop,
   `S` has two homomorphisms to the permutations of the cards, one with `c ↦ 1` and one with `c ↦ ρ`. They agree modulo
   an abelian normal subgroup, the turns of the cards at their places. So the stable letter of an HNN extension turns the
   first into the second, the base still embeds, and the assignment extends.
4. The assignment can be computed from `j`. So an algorithm for the finite quotients would solve the halting problem.
5. An algorithm for one generating family gives one for every other, and an algorithm for presentations gives one for
   tables. The matrices `(1 2; 0 1)` and `(1 0; 2 1)` generate a free group, and two diagonal blocks give `F₂ × F₂`.

## What this builds on

With the embedding theorem of [Higman (1961)](https://doi.org/10.1098/rspa.1961.0132) and the construction of
[Mihailova (1966)](https://mathnet.ru/eng/sm4223) as given, the proof takes about one page. What we add on this page are
the cards, by which a finite group singles out one program, and the stable letter in step 3 that turns one homomorphism
into another. The case of Higman's theorem in step 2 is proved directly.

* **What was known.** Rauzy (Theorem 2) has a residually finite group with solvable word problem and without CFQ. Dong and
  Rauzy (Theorem 3) show that no single algorithm works for all finitely generated groups of integer matrices.
  [Zirun Nie (9 December 2026)](https://ghoulrabbit.github.io/finite-quotients-subgroup-spectrum/) has a residually finite
  group with CFQ and finitely generated subgroups without. This was public before our proof and answers Problem 6.2.1 of
  the thesis. The large group there is not finitely presented, and linear groups are left open.
* **Finitely presented groups have CFQ:** J. C. C. McKinsey (1943), and for groups A. I. Mal'cev, V. H. Dyson and
  A. Mostowski, as told by Rauzy.
* **The cards** are similar to the lamplighter groups that Rauzy uses, by a method of Dyson (1974).
* **HNN extensions** are due to [Higman, B. H. Neumann and H. Neumann (1949)](https://doi.org/10.1112/jlms/s1-24.4.247),
  the lemma on reduced words to [Britton (1963)](https://doi.org/10.2307/1970200).
* **Machines as stable letters** are the classical way of P. S. Novikov, W. W. Boone and Britton. Configurations as
  integers are the idea of the [modular machines](https://doi.org/10.1016/s0049-237x%2808%2971327-2) of S. Aanderaa and
  D. E. Cohen (1980), who also proved [Higman's theorem](https://doi.org/10.1016/s0049-237x%2808%2971328-4) with them.
* **The free group of matrices** is I. N. Sanov's (1947), the halting problem A. M. Turing's, the normal form
  S. C. Kleene's.
* **Lean 4 and Mathlib,** in particular Mario Carneiro's partial recursive functions with their compiler to stack machines,
  and Chris Hughes's HNN extensions.

We opened the two papers with the questions, the thesis and Nie's paper. The other works are cited from reference lists and
surveys. We claim no approval by anybody cited here.

## Theorems that others can use

* `exists_twist`. Let `S` be a subgroup of `W`, and let `α, β : S → D` be homomorphisms that agree modulo an abelian normal
  subgroup `V` of `D`. Then `D × W` embeds in a group with an element that conjugates `(d, x)` to `(d α(x)⁻¹ β(x), x)`
  whenever `x` is in `S` and `d` is `α(x)` modulo `V`. In particular it conjugates `(α(x), x)` to `(β(x), x)`.
* `isFinitelyPresented_hnnExtension`. Let `φ` be an isomorphism between subgroups `A` and `B` of a finitely presented group
  `G`, and let `A` be finitely generated. Then the HNN extension of `G` by `φ` is finitely presented.
* `closure_inf_range`. Let `t` be the stable letter of an HNN extension of `G` that conjugates `A` to `B` by `φ`, and let `Z`
  be a subgroup of `G` such that `φ` maps `Z ∩ A` into `Z` and `φ⁻¹` maps `Z ∩ B` into `Z`. Then `⟨Z, t⟩ ∩ G = Z`.
* `exists_overgroup_of_rePred`. Let `U` be a recursively enumerable set of powers of two. The group with generators
  `a, b, c` in which `c` commutes with `b^t a b^(-t)` for all `t` in `U` embeds in a finitely presented group.

## Scope

The theorem is about assignments of given generators; it does not say that the list of all finite quotients of `P`, without
generators, cannot be computed. The subgroup is shown to exist and is not written down.

## How it was made

Found and formalized by AI agents, directed by Sauers; they wrote all text, this file included. The AI systems used are not
named here. No human expert has reviewed this work.

Released under the Apache License 2.0.

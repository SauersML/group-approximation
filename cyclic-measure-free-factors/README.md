# Every maximal cyclic subgroup of a countable free group is a measure free factor

## The question

In 2005 M. R. Bridson, M. Tweedale and H. Wilton asked at the end of [*Limit groups, positive-genus towers and
measure-equivalence*](https://arxiv.org/abs/math/0511275) (Ergodic Theory Dynam. Systems 27, 2007), for a free group
`F`:

> It is natural to ask if each maximal cyclic subgroup of F is a measure free factor.

The notion is due to D. Gaboriau, who asked in the same year in [*Examples of groups that are measure equivalent to the
free group*](https://arxiv.org/abs/math/0503181) (Ergodic Theory Dynam. Systems 25, 2005), Question 3.9:

> What are all the measure free-factors of the free group F_2?

If a group `Γ` is a free product `Λ * Λ'`, then `Λ` is called a free factor. For a *measure free factor* one asks this
only for the orbits. Let `Γ` act on a probability space such that the measure is preserved and almost every point has
trivial stabilizer. Two points are related if they lie in one orbit of `Γ`. The subgroup `Λ` is a measure free factor
if, for some action of this kind, the relation of `Γ` is the free product of the relation of `Λ` and some other Borel
equivalence relation `S`: the two together generate it, and there is no cycle whose steps are alternately in the one and
in the other, unless two consecutive points are equal.

## The answer

**Yes: every maximal cyclic subgroup of a countable free group is a measure free factor.**

In the free group on `a` and `b`, the commutator `a b a⁻¹ b⁻¹` generates no free factor, since its exponent sums are
`0`. Gaboriau showed that it generates a measure free factor all the same: it is the boundary curve of a torus with
one hole. By the theorem no geometry is needed: the only obstacle is that the element is a proper power.

**What was known.** The theorem was known for several families of words: for products of commutators (Gaboriau, 2005),
for `aᵏ bⁿ` and some longer words (J. Alonso, 2012), and for words such as `v w` with nontrivial `v` and `w` in
disjoint sets of generators (C. T. Conley, D. Gaboriau, A. S. Marks and R. D. Tucker-Drob, 2021); the exact families
are listed below. D. Shlyakhtenko proved the parallel theorem for von Neumann algebras
([arXiv:2610.19590](https://arxiv.org/abs/2610.19590), version 2, Theorem 6.5): for `g ≠ 1` in a free group `F_n` with
`n ≥ 2`, the algebra `W*(g)` is freely complemented in `L(F_n)` exactly if `g` is not a proper power. That version was
sent to arXiv on 15 December 2026, one day before the proof here became public. Its theorem says nothing about actions
and does not contain the one here.

**Why it is interesting.** One can glue along measure free factors. Bridson, Tweedale and Wilton show what a yes gives
(their Theorem 4.2, from Gaboriau's Theorems 3.13 and 3.17): if `C` is a maximal cyclic subgroup of a nontrivial free
group `F` of finite rank, and `C` is identified with a direct factor `ℤ` of `ℤⁿ`, then `F *_C ℤⁿ` is measure equivalent
to a free group. By the same theorem so is the double `F *_C F`. This consequence is not formalized.

## The two theorems

1. **`bridsonTweedaleWilton`.** Let `F` be a countable free group, of finite or infinite rank, and let `C` be a cyclic
   subgroup that is not contained in a larger one. Then `C` is a measure free factor of `F`.
2. **`isMeasureFreeFactor_zpowers_iff`.** Let `F` be a countable free group and `g ≠ 1` an element of `F`. Then `g`
   generates a measure free factor exactly if `g` is not a proper power, that is, if `hᵏ = g` with a natural number `k`
   holds only for `k = 1`.

The second theorem answers Gaboriau's question for the cyclic subgroups. The proof in Lean assumes no other theorem.

## The idea

Join each point `x` to `s x`, for every free generator `s`. This makes each orbit of the free group a tree. The path
from `x` to `g x`, continued in both directions, is the *line* of `x`. Cut each line into long random intervals. For
each interval add one new edge between its two ends, and remove one old edge inside it. On the first points of the
intervals the new edges then give the orbits of `g`, and the old edges that are left give `S`; every other point is
related by `S` only to itself. But an old edge can lie on several lines. So the intervals get *levels*, and an
interval of level `l` gives up an edge only where all other lines have a higher level.

1. **Free products are linear algebra.** For an equivalence relation `R` on `X` let `I(R)` be the span of all
   differences `[x] - [y]` with `x R y`, in the vector space with basis `X`. If `I(R₁)` and `I(R₂)` have only `0` in
   common, there is no alternating cycle. The converse is true as well.
2. **The exchange.** Record which chosen edge lies on the path of which interval. This matrix is triangular with
   respect to the levels, and its diagonal has no zero. So the paths of the intervals and the edges that are left form a
   basis of the edge space. By step 1 this gives the free product.
3. **Two lines have little in common.** If `g` is not a proper power, `q gᵏ q⁻¹` with `k ≠ 0` lies in `⟨g⟩` only if `q`
   does. This is where proper powers are excluded.
4. **The action.** The group acts on a compact group: the product of one copy of the 2-adic integers for each right
   coset of `⟨g⟩`. So every line carries an independent random 2-adic integer that grows by `1` under `g`. Its residues
   modulo powers of 2 cut the line into blocks of all sizes and mark some of them at random.
5. **The levels are finite.** A block of the size number `l` has no suitable edge with probability at most
   `exp(-c·4ˡ)`, up to a factor that grows only exponentially in `l`. By the lemma of Borel and Cantelli almost every
   point has a level.

For the converse let `⟨g⟩` be a measure free factor and let `h` commute with `g`. Then `[h] - [1]` splits in exactly one
way into a part along `⟨g⟩` and a part along `S`. If `h` were not in `⟨g⟩`, the second part would mark a finite nonempty
set of points on almost every orbit of `g`, in a measurable way. Poincaré's recurrence theorem excludes that.

## What this builds on

* **The notions and the converse are Gaboriau's:** free products of relations ([*Coût des relations d'équivalence et
  des groupes*](https://doi.org/10.1007/s002229900019), 2000, Déf. IV.9), measure free factors (Definition 3.1 of the
  paper of 2005), and the first example that is not a free factor (Theorem 3.2). The same paper remarks that a proper
  power does not generate a measure free factor. The argument there uses ℓ²-Betti numbers; the one here is elementary.
* **The plan of the proof is Gaboriau's too:** for the product of commutators, Theorem 3.2 adds the edges of the
  subgroup and removes old edges at random such that a tree remains. Gaboriau thanks Y. Peres for crucial indications
  there. The edges to remove come from a planar picture in that proof, and from the levels here.
* **Families of words were known.** J. Alonso ([*Measure free factors of free
  groups*](https://arxiv.org/abs/1202.0571), 2012) proved the theorem for `aᵏ bⁿ` and for the words `x y₁ x^{m₁} y₁⁻¹
  ⋯ y_k x^{m_k} y_k⁻¹`. C. T. Conley, D. Gaboriau, A. S. Marks and R. D. Tucker-Drob ([*One-ended spanning subforests
  and treeability of groups*](https://arxiv.org/abs/2104.07431), 2021) proved it for `v w`, where `v` and `w` are
  nontrivial words in disjoint sets of generators, and for `v t w t⁻¹`, where `t` is a generator that does not occur
  in the nontrivial words `v` and `w`. For these words they prove more: the relation splits for *every* free action.
* **What is added here:** all elements that are not proper powers, with an action built for the purpose.
* **The parallel for von Neumann algebras,** the theorem of Shlyakhtenko named above, answers a question of R.
  Boutonnet and S. Popa ([2023](https://arxiv.org/abs/2302.13355), Remark 1.4), a case of Popa's question whether
  every maximal amenable subalgebra of `L(F_n)` is freely complemented ([2018](https://arxiv.org/abs/1811.11016),
  Questions 5.5).
* **Classical tools:** subgroups of free groups are free (J. Nielsen, O. Schreier), the derivatives of R. Fox, and
  co-induced actions (Section 3.4 of Gaboriau's paper of 2005, with thanks to R. Sauer).
* **Lean 4 and Mathlib,** with the work of all their contributors.

We claim no approval by anybody cited here.

## What can be reused

* `exists_eq_succ_of_disjoint` and `eq_zero_of_no_cycle`: step 1, for any two equivalence relations on any set and any
  field.
* `mem_zpowers_of_isMeasureFreeFactor`: in every countable group, if an element `g` of infinite order generates a
  measure free factor, then `⟨g⟩` contains every element that commutes with `g`.
* `exists_odometer`: for every element `g` of infinite order in a countable group, the action of step 4.
* `LevelData.sup_complement` and `LevelData.disjoint_complement`: step 2, for every free action of a free group whose
  `⟨g⟩`-orbits are cut into intervals with levels.

## Scope

Gaboriau's question is answered only for cyclic subgroups. The theorem finds one suitable action; which
subgroups split for every action is a question of Conley, Gaboriau, Marks and Tucker-Drob. Bridson, Tweedale and
Wilton also ask about the maximal abelian cyclic subgroups of towers, and that is not answered here.

## How it was made

AI agents, directed by Sauers, found and formalized the proof; they wrote all text, this file included. The AI systems
used are not named here. No human expert has reviewed this work.

Released under the Apache License 2.0.

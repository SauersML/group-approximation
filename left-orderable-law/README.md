# A left-orderable group that satisfies a law is locally indicable

## The question

A group is *left-orderable* if it has a total order with `ab ≤ ac` whenever `b ≤ c`. It is *locally indicable* if
every finitely generated subgroup other than the trivial one maps onto the integers. A *law* is a nontrivial reduced
word that becomes `1` whatever elements of the group replace its letters. For example, `x y x⁻¹ y⁻¹` is a law of the
commutative groups.

* **Andrés Navas, 2007** ([On the dynamics of (left) orderable groups](https://arxiv.org/abs/0710.2466), page 32 of
  version 6; "orderable" means left-orderable there): "The (apparently easier) question of the local indicability for
  orderable groups satisfying a non-trivial law (or identity) is still interesting."
* **Andrés Navas, 2014** ([Groups, orders, and laws](https://arxiv.org/abs/1405.0912), page 2): "even for
  left-orderable groups satisfying a law, local indicability remains an open question."

## The answer

**Theorem.** Every left-orderable group that satisfies a law is locally indicable.

A left order by itself gives no homomorphism onto the integers: there are finitely generated left-orderable groups
that are simple (Hyde and Lodha, 2019). The theorem says that one identity, whatever it is, already excludes this.
Locally indicable groups are always left-orderable (Burns and Hale, 1972). So among groups with a law the two notions
are the same.

**`k`-Engel groups.** Herzog, Longobardi and Maj asked in 2009
([slides](https://mathshistory.st-andrews.ac.uk/Groups/2009/slides/longobardi-maj.pdf), page 70 of the file): "Is
every RO k-Engel group locally indicable?" Here RO means right-orderable. For a fixed `k` the `k`-Engel condition is a
law, so the answer is yes, and [`Engel.lean`](LeftOrderableLaw/Engel.lean) proves it. For `k ≤ 4` it was known:
Longobardi and Maj proved in 1997 that right-orderable 4-Engel groups are nilpotent. Problem 2.8 in the [list of
Bludov, Glass, Kopytov and Medvedev (2009)](https://arxiv.org/abs/0906.2621), due to A. H. Rhemtulla, asks whether
these groups have a Conrad right order. By Conrad and Brodskii this means the same. The slides and Problem 2.25 of the
list also ask whether they are nilpotent. This follows from our theorem and a known one that is not formalized here:
`k`-Engel groups with a Conrad right order are nilpotent (page 75 of the file).

The proof in Lean does not assume any other theorem.

## The idea of the proof

Let `K` be a finitely generated group with a left order and a law, not trivial. It acts on a complete chain, the chain
of its lower sets, and preserves the order. Look at this chain only near its top. Call an element *quiet* if it has
fixed points arbitrarily close to the top.

1. **Ping-pong for short words.** Let `g` and `h` be two elements whose fixed points alternate many times, so that
   each of them moves the intervals around the fixed points of the other off themselves. Then every short reduced word
   in `g` and `h` carries a point along this row, at most one place for each letter, and never back to where it
   started. So no short word is trivial. A law excludes this.
2. **One element for many intervals.** If for each of finitely many intervals some element of a group moves the
   interval off itself, then one element of the group does it for all of them. Proof by induction: let `k` move the
   last interval, and let `j` move each of the others together with its image under `k`. Then `jk` or `j⁻¹k` moves
   all.
3. **Common fixed points.** Let two subgroups each have common fixed points arbitrarily close to the top. If they did
   not share such points, the fixed points of the two subgroups would alternate for ever. By step 2 one element from
   each subgroup would then form a long row, against step 1. So the quiet elements form a normal subgroup, and it is
   not all of `K`, because the finitely many generators have no common fixed point near the top.
4. **An order from both sides.** An element that is not quiet moves all points near the top up, or all of them down.
   This gives a total preorder on `K` that is invariant under multiplication from both sides.
5. **The homomorphism.** A finitely generated group with such a preorder maps onto the integers. For a suitable `f`
   count how many powers of `f` lie below `aⁿ`, and divide by `n`; the limit is a homomorphism to the real numbers.
   Its image is finitely generated, so it is free abelian.

## What this builds on

* **Step 1 is in Navas's paper of 2014.** Lemma 5.1, Example 5.3 and Remark 5.4 there show that two elements with
  enough intertwined fixed points do not satisfy a given law. Navas calls the argument (page 4) "a kind of “finite
  ping-pong lemma” that seems having been unexploited in full generality though widely known to the specialists" and
  compares it with work of Brin and Squier (1985) and of Brin (2010). Our version follows a word letter by letter and
  needs no powers.
* **The plan** that a law excludes long alternation, and that this should be enough, is in the book of Deroin, Navas
  and Rivas ([Groups, Orders, and Dynamics](https://arxiv.org/abs/1408.5805)). By Proposition 4.1.9 a law bounds the
  length of their resilient pairs, for all left orders of the group at once. Question 3.2.20 asks whether such a bound
  makes the group locally indicable. Our rows are close to these pairs but not the same, and we do not claim an answer
  to that question.
* **What we add** is step 2, which passes from two elements to two subgroups, and the decision to look only at one end
  of the chain.
* **From many letters to two:** the free group of rank two contains the free groups of higher rank. Navas uses this in
  the same place.
* **The action on lower sets** is a form of the classical action of a countable left-ordered group on the line.
* **Step 5** is classical: O. Hölder and P. Conrad. The limit exists by M. Fekete's lemma.
* **What was known.** Left-orderable groups are locally indicable if they are amenable (Witte Morris, 2006) or have no
  free subsemigroup of rank two (Longobardi, Maj and Rhemtulla, 1995 and 2000), and Linnell (2001) treats a large
  class of groups without non-abelian free subgroups. For groups of analytic diffeomorphisms of a closed interval
  (Navas, 2014, Theorem A) and of piecewise linear maps of an interval (Bleak, 2009, with Akhmedov, 2003, as Navas
  explains on page 4; see also Akhmedov, [arXiv:1105.4908](https://arxiv.org/abs/1105.4908), Corollary 1.3) a law even
  implies solubility. Other criteria against laws or for free subgroups, for groups that act on a space or on the
  line, are due to Abért ([2005](https://arxiv.org/abs/math/0306364)), to Kim and Koberda
  ([2021](https://arxiv.org/abs/2106.15532), Theorem 3.6.25) and to Beklaryan (2025).
* **`k`-Engel groups.** Navas noted in 2007 that a positive answer for laws gives local nilpotence of left-orderable
  groups with an Engel identity. The known theorem on nilpotence is due to Kim and Rhemtulla (1993) for orders
  invariant from both sides; for locally indicable groups see also Kim and Rhemtulla (1995) and Glass, *Partially
  ordered groups*, Theorem 6.G.
* **Lean 4 and Mathlib,** with the work of all their contributors.

We opened both papers of Navas, the book of Deroin, Navas and Rivas, the slides and the problem list. The other works
are cited from these texts, from abstracts and from excerpts; the book of Kopytov and Medvedev, *Right-ordered groups*
(1996), was not opened. We claim no approval by anybody cited here.

The proof is also written out as a [paper of seven
pages](https://github.com/SauersML/group-approximation/tree/main/papers/law-line), for actions on the line.

## Theorems that others can use

* `exists_moving`: step 2, for every group that acts on a totally ordered set and preserves the order.
* `Row.lift_ne_one`: step 1, for two elements of such a group and words of bounded length.
* `nearTop_sup`: step 3, for groups in which any two elements satisfy a nontrivial relation of bounded length. This is
  the same as satisfying a law; Lean proves the direction that the theorem needs.
* `exists_surjective_int_of_action`: a finitely generated group of this kind that acts on a complete chain and
  preserves the order, without common fixed points near the top, maps onto the integers.
* `exists_surjective_int`: step 5. The preorder is invariant from both sides, total, and has some element above `1`.
* `satisfiesLaw_of_engel`: the `n`-Engel condition is a law in the sense of `SatisfiesLaw`. With it
  `locallyIndicable_of_engel` answers the question on `k`-Engel groups.

## Scope

[`Challenge.lean`](LeftOrderableLaw/Challenge.lean) states the theorem for groups of any size. The trivial subgroup is
left out, as in the slides of 2009. Linnell's larger question, whether all left-orderable groups without non-abelian
free subgroups are locally indicable, is not answered: such a group need not satisfy a law. Thompson's group `F` is an
example (Navas, 2014, page 12). The theorem gives homomorphisms onto the integers and says nothing about solubility.

## How it was made

AI agents, directed by Sauers, found and formalized the proof; they wrote all text, this file included. The AI systems
used are not named here. No human expert has reviewed this work.

Released under the Apache License 2.0.

# A left-orderable group that satisfies a law is locally indicable

## The question

A group is *left-orderable* if it has a total order with `ab ≤ ac` whenever `b ≤ c`. It is *locally indicable* if
every finitely generated subgroup other than the trivial one maps onto the integers. A *law* is a nontrivial reduced
word that becomes `1` whatever elements of the group replace its letters. For example, `x y x⁻¹ y⁻¹` is a law of the
commutative groups.

* **Andrés Navas, 2007** ([On the dynamics of (left) orderable groups](https://arxiv.org/abs/0710.2466), page 32 of
  version 6; "orderable" means left-orderable there): "The (apparently easier) question of the local indicability for
  orderable groups satisfying a non-trivial law (or identity) is still interesting."
* **The problem list of Bludov, Glass, Kopytov and Medvedev, 2009** ([Unsolved problems in ordered and orderable
  groups](https://arxiv.org/abs/0906.2621), comment on Problem 2.35, page 16): "A. Navas has pointed out that there
  seems to be no known example of a right-orderable group satisfying a group identity which is not Conrad
  right-orderable." By Conrad and Brodskii, Conrad right-orderable means the same as locally indicable.
* **Andrés Navas, 2014** ([Groups, orders, and laws](https://arxiv.org/abs/1405.0912), page 2): "even for
  left-orderable groups satisfying a law, local indicability remains an open question."

## The answer

**Theorem 1.** Every left-orderable group that satisfies a law is locally indicable.

It is enough that every finitely generated subgroup satisfies a law of its own.

A left order by itself gives no homomorphism onto the integers: there are finitely generated left-orderable groups
that are simple (Hyde and Lodha, 2019). The theorem says that one identity, whatever it is, already excludes this.
Locally indicable groups are always left-orderable (Burns and Hale, 1972). So among groups with a law the two notions
are the same.

**Theorem 2.** Every right-orderable `k`-Engel group is locally indicable, for every `k`.

Herzog, Longobardi and Maj asked this in 2009
([slides](https://mathshistory.st-andrews.ac.uk/Groups/2009/slides/longobardi-maj.pdf), page 70 of the file): "Is
every RO k-Engel group locally indicable?" It follows from Theorem 1, because for a fixed `k` the `k`-Engel condition
is a law. For `k ≤ 4` it was known (Longobardi and Maj, 1997), and for lattice-orderable groups for every `k` (N. Ya.
Medvedev, 1988, page 62 of the file; Kim and Rhemtulla, 1993). A. H. Rhemtulla's Problem 2.8 in the list of 2009 asks
for a Conrad right order on these groups, which means the same.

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
5. **The homomorphism.** For a suitable `f` let `m` be the largest exponent with `fᵐ ≤ aⁿ`, and divide `m` by `n`. For
   growing `n` this has a limit, and the limit is a homomorphism to the real numbers. Its image is finitely generated,
   so it is free abelian, and `K` maps onto the integers.

A [paper of seven pages](https://github.com/SauersML/group-approximation/tree/main/papers/law-line) tells the same
proof for actions on the line.

## What this builds on

* **Step 1 is in Navas's paper of 2014** (Lemma 5.1, Example 5.3, Remark 5.4). It calls the argument "a kind of
  “finite ping-pong lemma” that seems having been unexploited in full generality though widely known to the
  specialists" and compares it with work of Brin and Squier (1985) and of Brin (2010). Our version follows a word
  letter by letter and needs no powers.
* **Step 2 is known for the line:** Bleak, Kassabov and Matucci ([2011](https://arxiv.org/abs/0910.0218), Lemma 3.9).
  With it and ping-pong they show that in a group of homeomorphisms of the circle without non-abelian free subgroups
  the elements with a fixed point form a normal subgroup (Lemma 1.9, Corollary 3.10). Step 3 has the same plan. Our
  proof of step 2 is a different one and works on every totally ordered set.
* **The plan** that a law excludes long alternation, and the question whether this is enough, are in the book of
  Deroin, Navas and Rivas ([Groups, Orders, and Dynamics](https://arxiv.org/abs/1408.5805), Proposition 4.1.9 and
  Question 3.2.20). Our rows are close to their resilient pairs but not the same: a resilient pair prescribes in which
  direction each element moves, a row does not. We do not claim an answer to that question.
* **What we add.** Step 2 gives one element for finitely many intervals only. On the circle this is enough, because
  the circle is compact; near the end of a line there are infinitely many. But a law already excludes a row of finite
  length, so finitely many are enough again. We look only at one end of the chain, where the elements that are not
  quiet give an order invariant from both sides. Both tools, the finite ping-pong and the one element, were in print;
  we found nobody who had put these two together for a law.
* **Classical:** the action of a left-ordered group on a chain, free groups of higher rank in the free group of rank
  two, and step 5 (O. Hölder, P. Conrad; the limit exists by M. Fekete's lemma).
* **Known cases.** Left-orderable groups are locally indicable if they are amenable (Witte Morris, 2006) or have no
  non-abelian free subsemigroup (Longobardi, Maj and Rhemtulla, 1995 and 2000). This contains Theorem 1 for semigroup
  laws, the laws that equate two positive words, because a group with such a law has no non-abelian free subsemigroup.
  Longobardi and Maj state this case in a paper of [1998](https://doi.org/10.1007/BF02925836). Linnell (2001) treats a
  large class of groups without non-abelian free subgroups. A law even implies solubility for groups of analytic
  diffeomorphisms of a closed interval (Navas, 2014, Theorem A) and of piecewise linear maps of an interval (Bleak,
  2009, with Akhmedov, 2003; see also [arXiv:1105.4908](https://arxiv.org/abs/1105.4908)).
* **Larger groups.** W. C. Holland proved that the group of all automorphisms of a totally ordered set is soluble if
  it satisfies a law ([1985](https://doi.org/10.1090/S0002-9947-1985-0776402-7)), and that lattice-ordered groups with
  a law are normal-valued ([1976](https://doi.org/10.1090/S0002-9939-1976-0406902-0)), hence locally indicable. Every
  left-orderable group lies in groups of both kinds, but its law need not hold in them.
* **Lean 4 and Mathlib,** with the work of all their contributors.

We opened both papers of Navas, the paper of Bleak, Kassabov and Matucci, the book of Deroin, Navas and Rivas, the
slides and the problem list. The other works are cited from these texts, from abstracts, reviews and excerpts.
`formalization.yaml` has the details and some more criteria against laws. The papers of Holland and the book of
Kopytov and Medvedev, *Right-ordered groups* (1996), were closed to us. We claim no approval by anybody cited here.

## Theorems that others can use

* `exists_moving`: step 2, for every group that acts on a totally ordered set and preserves the order.
* `Row.lift_ne_one`: step 1, for two elements of such a group and words of bounded length.
* `nearTop_sup`: step 3, for groups in which any two elements satisfy a nontrivial relation of bounded length. This is
  the same as satisfying a law; Lean proves the direction that the theorem needs.
* `exists_surjective_int_of_action`: a finitely generated group of this kind maps onto the integers if it acts on a
  complete chain, preserves the order and has no common fixed points near the top.
* `exists_surjective_int`: step 5, for a total preorder that is invariant from both sides and has some element above
  `1`.
* `IsEngel.satisfiesLaw`: `k`-Engel groups satisfy a law.

## Scope

[`Challenge.lean`](LeftOrderableLaw/Challenge.lean) states both theorems, for groups of any size. The trivial subgroup
is left out, as in the slides of 2009. Linnell's larger question, whether all left-orderable groups without
non-abelian free subgroups are locally indicable, is not answered: such a group need not satisfy a law. Thompson's
group `F` is an example (Navas, 2014, page 12). The theorems give homomorphisms onto the integers and say nothing
about solubility.

That right-orderable `k`-Engel groups are even nilpotent, which the slides, Problem 2.25 of the list and the book of
Deroin, Navas and Rivas ask, follows from Theorem 2 and a known theorem that is not formalized here: `k`-Engel groups
with a Conrad right order are nilpotent (page 75 of the slides; Kim and Rhemtulla, 1995; Glass, *Partially ordered
groups*, Theorem 6.G). Navas noted in 2007 that a positive answer for laws has such a consequence.

## How it was made

AI agents, directed by Sauers, found and formalized the proof; they wrote all text, this file included. The AI systems
used are not named here. No human expert has reviewed this work.

Released under the Apache License 2.0.

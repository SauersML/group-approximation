# Two finite polyhedra that dominate each other and are not homotopy equivalent

**The question.** A space `X` *dominates* a space `Y` if `Y` is a retract of `X` up to homotopy: there are maps `Y → X → Y` whose
composite can be deformed to the identity. If each of two spaces dominates the other, are they the same up to homotopy? K. Borsuk
asked this in 1967, in *Theory of Retracts* (Chapter IX, Problem (12.7)). D. Kołodziejczyk quotes it in 2018
([Topology Appl. 241, 50–61](https://doi.org/10.1016/j.topol.2018.02.016), p. 51) as

> "Is it true that two ANR's homotopy dominating each other have the same homotopy type?"

and in almost the same words in 2014 ([arXiv:1411.1032](https://arxiv.org/abs/1411.1032), Problem 4). ANRs, the absolute neighbourhood
retracts, are a large class of spaces that contains all finite polyhedra; by a theorem of J. West (1975) every compact ANR is homotopy
equivalent to one, so for polyhedra the question is the same. Borsuk himself repeats it for polyhedra in 1980, with J. Dydak ("remains
open", *What is the theory of shape?*, Bull. Austral. Math. Soc. 22, p. 168), and J. Dydak, A. Kadlof and S. Nowak state it for a wider
class in their problem list of 1981.

A stricter form is older. In 1946 Borsuk asked about two ANRs, each of them homeomorphic to a retract of the other: are their homotopy
groups isomorphic, and are they of the same homotopy type? T. Ganea quotes this in 1952 ([*Remark on R-equivalent
spaces*](https://real-j.mtak.hu/7426/), p. 295) after S. Eilenberg's problem list of 1949, and proves that the answer is yes under a
further condition.

Next to it stands a question posed by M. Moron, published by J. M. Sanjurjo in *Open Problems in Topology II* (edited by E. Pearl,
2007) as Problem 1436. D. Kołodziejczyk gives it in 2018 (p. 51) as

> "Is there a polyhedron P dominating a sequence of polyhedra {P_i} where P_i homotopy dominates P_{i+1}, but P_i and P_{i+1}
> have different homotopy types, for every i ∈ N?"

**The answers.** No to Borsuk's question, already for finite polyhedra of dimension two, and yes to Moron's. In dimension one the answer
to Borsuk's question is yes (arXiv:1411.1032, p. 2), so two is the smallest possible dimension.

The two questions of 1946, as Ganea quotes them, are about ANRs and do not ask for compactness. With ANRs that are not compact T. E.
Stewart gave the answer no in 1958 (*On R-equivalent spaces*); we know this only from arXiv:1410.5465, Remark 3.11. For compact ANRs the
answer to both is no as well. This follows from the construction by a short argument that is not in Lean (see Scope).

**An example of 1943.** Before Borsuk asked, R. H. Fox wrote (*On homotopy type and deformation retracts*, Ann. of Math. 44 (1943),
40-50, p. 43):

> "It may happen, even for compact ANR-sets A and B, that no map of A into B has a 2-sided inverse although maps of A into B can be
> found with either right or left inverses."

Inverses are meant up to homotopy. The example there is the product of countably many figure eights, and the product of that space with a
circle. Each is a retract of the other, and their fundamental groups differ. These two spaces are not ANRs in the sense used here, because
their fundamental groups are uncountable and that of a compact ANR is finitely presented. So the example does not answer the question for
ANRs. For compact metric spaces in general it gives the answer no, before the question was asked. We know of no source that discusses this
point. For polyhedra Borsuk still calls the question open in 1980.

**Why it is interesting.** For sets there is the theorem of Cantor and Bernstein: if each of two sets fits into the other, they have
the same size. Borsuk asks for the same in topology, where "fits into" means "is a retract up to homotopy". It holds for closed
manifolds and for many kinds of fundamental groups. It fails in general, as W. T. Gowers showed in 1996 for Banach spaces and their
complemented subspaces.

## What is proved

Nothing is assumed: no published theorem stands as a hypothesis. All polyhedra are finite, connected and of dimension at most two.

1. **`exists_polyhedra_pair`.** There are two polyhedra that dominate each other and are not homotopy equivalent.
2. **`borsukQuestion_no`.** So two compact ANRs that dominate each other need not have the same homotopy type.
3. **`exists_self_domination`.** There are a polyhedron `P` and maps `r, s : P → P` such that `r ∘ s` is homotopic to the identity, but
   `r` is not injective on the fundamental group. So `r` is not a homotopy equivalence. The map `r` goes from one polyhedron of theorem 1
   to the other one and back.
4. **`exists_moron_sequence`.** There are polyhedra `P` and `Q 0, Q 1, Q 2, …` such that `P` dominates every `Q i`, and `Q i` dominates
   `Q (i+1)`, but the two are not homotopy equivalent, for every `i`. This is a corollary of theorem 1: the two
   polyhedra take turns.

## The idea

There is a finitely presented group `G ≠ 1` with `G ≅ G × G`. Such a group can swallow a copy of itself. From it we build a group that
swallows `G` in two places at once. Let `U` be the semidirect product `(G ∗ ℤ) ⋊ G`, where the second `G` acts on the first one by
conjugation and fixes `ℤ`.

1. **Two groups.** `U` is a retract of `U × G`; forget the factor. For the other direction write `U` with `G × G` in place of `G`, in both
   positions. Now remove the second factor in the free product only. The second factor below then has nothing left to act on, and it
   splits off as a direct factor. So `U × G` is a retract of `U`.
2. **They differ.** If two normal subgroups of `U` commute with each other, one of them is abelian; this follows from reduced words in
   the free product `G ∗ ℤ`. So `U` is not a product of two groups that are not abelian, and `U` is not isomorphic to `U × G`.
3. **From groups to spaces.** Both groups have finite presentations, and so finite complexes of dimension two. A retraction of groups
   gives a domination of complexes once enough spheres are added to the larger one. For both directions at once the numbers of spheres
   must fit, and here homology enters. `G` is a Steinberg group, and its first two homology groups vanish. So the same numbers of spheres
   serve both directions. The way from `U × G` to `U` and back forgets the factor `G`; this is the map `r` of theorem 3.
4. **From complexes to polyhedra.** Each complex is embedded in a normed space, in a union of finitely many convex sets that can be pushed
   onto it. The corners of these sets are the vertices of a finite simplicial complex, and this complex is collapsed to dimension two.

**How far this is from print.** The way through groups was proposed in 2014, and pairs of groups as in steps 1 and 2 are public since 30
November 2026. Such a pair alone is not enough: the groups have no finite classifying spaces, and with complexes of dimension two the
numbers of spheres must agree in both directions. This step from groups to spaces is what we did not find in print. Steps 3 and 4 take
more than half of the formal proof.

## What others can use

- **`retracts_of_mulEquiv_prod`.** If `G ≅ G × H` and both groups are not abelian, then `U(G)` and `U(G) × H` are retracts of each other
  and not isomorphic. Here `U(G) = (G ∗ ℤ) ⋊ G`, and nothing has to be finitely presented.
- **`exists_group_iso_square`.** A finitely presented group, not trivial, that is isomorphic to its own square.
- **`dominates_killPres`.** Let `A` be a finite presentation. Add letters `h_i` whose relators have a special form (`ProductData`),
  which makes their group perfect with trivial second homology, and let the `h_i` commute with finitely many given words. Then the new
  complex dominates the complex of `A`, once explicit numbers of
  spheres are added to both. By `exists_data` every finitely presented perfect group with trivial second homology has relators of this
  form.
- **`mulEquiv_of_homotopyEquiv`.** If the complexes of two finite presentations are homotopy equivalent, then the two groups are
  isomorphic. The proof does not compute a fundamental group.
- **`exists_finComplex_card_le_three`.** The complex of a finite presentation is homotopy equivalent to a finite simplicial complex of
  dimension at most two.
- **`isCompactANR_space`.** The space of a finite simplicial complex in a normed space is a compact ANR, by one explicit formula.

## What this builds on

- **The way through groups** was proposed by R. Komendarczyk, S. Kwasik and W. Rosicki in 2014
  ([arXiv:1410.5465](https://arxiv.org/abs/1410.5465), Question 3.1). They ask for two finitely presented groups that are retracts of
  each other and not isomorphic. If both also have finite classifying spaces, these spaces answer Borsuk's question. The groups here have
  none, and step 3 takes the place of this condition.
- **Such a pair of groups was known before,** and the groups here are a third pair. UlteriorAI gave one on 30 November 2026 on
  Left to Solve ([160971](https://github.com/lefttosolve2/open-math-agents/pull/160971)), with two steps taken from published theorems.
  shubhamphal gave another one with a complete Lean proof on 8 December
  ([227438](https://github.com/lefttosolve2/open-math-agents/pull/227438)). M. Ramana had asked for one on MathOverflow in 2017.
- **Polyhedra that dominate themselves.** Theorem 3 answers a question that D. Kołodziejczyk asked in 2014 (arXiv:1411.1032, p. 1): "Is it
  true that for every polyhedron P, each homotopy domination of P over itself is a homotopy equivalence?" The first answer that we know is
  not ours. It is due to A. Henriksson ([26 November 2026](https://doi.org/10.5281/zenodo.24571309), Proposition 2 and Section 4): a
  polyhedron of dimension four, with a map that is an isomorphism on the fundamental group.
  [aiXiv:2612.02318](https://aixiv.online/abs/2612.02318), written by an AI system and submitted by D. M. Hamdy, has another example in
  Proposition 5 (6 December 2026), of dimension five. A later preprint of A. Henriksson ([11 December
  2026](https://doi.org/10.5281/zenodo.25106089), Section 7.2) contains an example of dimension three, again with an isomorphism on the
  fundamental group. Added here: the dimension is two, and the map is not injective on the fundamental group.
- **When the answer to Borsuk's question is yes.** For closed manifolds: I. Berstein and T. Ganea (1959); for Poincaré complexes: S.
  Kwasik ([1984](https://doi.org/10.4153/CMB-1984-069-1)). In dimension one: a finite connected polyhedron is a wedge of circles up to
  homotopy, and two free groups of finite rank that map onto each other have the same rank (arXiv:1411.1032, p. 2, names J. Nielsen 1921
  and H. Hopf 1931 for the group theory). For polyhedra whose fundamental group is polycyclic-by-finite: D. Kołodziejczyk
  ([2005](https://doi.org/10.1016/j.topol.2003.09.016)); see also arXiv:1410.5465, Corollary 1.3. In dimension two D. Kołodziejczyk showed
  in 2016 and 2018 that a condition on the fundamental group is enough.
- **Outside compact ANRs** the answer "no" was known. T. E. Stewart (1958) has ANRs that are not compact. The earliest compact example
  that we know is the one of R. H. Fox (1943) described above. C. E. Robinson's thesis (*A Generalization of Retracts*, University of
  Alabama, 1962, Example 2.15) gives it again, with credit to Fox. Other compact continua that are not ANRs are in arXiv:1410.5465,
  Theorem 3.5, by Komendarczyk, Kwasik and Rosicki.
- **The group `G`.** The first finitely presented group `G ≅ G × G ≠ 1` that we know is due to W. Ji and J. Yang (14 December 2026,
  [doi:10.13140/RG.2.2.26320.14080](https://doi.org/10.13140/RG.2.2.26320.14080)). The one used here is another one. Finitely generated
  ones are due to J. M. Tyrer Jones (1974) and D. Meier (1982), and R. Hirshon and D. Meier (1992) called the finitely presented case
  open. G. Baumslag and C. F. Miller ([1988](https://doi.org/10.1112/blms/20.3.239)) had a finitely presented group, not trivial, that
  maps onto its own square. The step from a ring isomorphic to its square to such a group appeared before us in I. Chifan, D. Drimbe and
  A. Ioana ([3 December 2026](https://arxiv.org/abs/2612.06551)).
- **Groups that are proper retracts of themselves.** Both groups of such a pair have this property. D. Kołodziejczyk asked in 2014 for a
  finitely presented one (arXiv:1411.1032, Problem 2). bufoproover gave one before us, in a Lean proof of
  [5 December 2026](https://github.com/lefttosolve2/open-math-agents/pull/195952).
- **The tools:** Hopf's formula for the second homology of a group; finite presentations of Steinberg groups after S. Krstić and J. McCool
  (1999); and J. H. C. Whitehead's theorem that two finite complexes of dimension two with the same group agree after adding spheres, and
  his collapses. The acknowledgements in `formalization.yaml` name the others.
- **What is added here:** the group `U`, the step from groups to spaces without finite classifying spaces, dimension two, and the formal
  proof. No earlier answer to Borsuk's or to Moron's question was found; `formalization.yaml` says what was searched and what was not.

Borsuk's book, the lists of 1949, 1981 and 2007, the papers of West, Stewart, Berstein and Ganea, Gowers, Kwasik, Tyrer Jones, Meier (1982),
Baumslag and Miller, and Krstić and McCool, and Kołodziejczyk's of 2005 and 2016 were not opened; they are cited after abstracts, extracts,
reviews or papers that quote them. We claim no approval by anybody cited here.

## Scope

That two is the smallest possible dimension is quoted and not proved here. The theorems do not say what the fundamental groups of the
polyhedra are. The sequence in the proof of theorem 4 has two homotopy types and not infinitely many.

The question of 1946 is not treated in Lean. The argument is this. Thicken the two polyhedra to compact domains `V` and `W` in `ℝ⁵`.
Let `s : V → W`, with values in the interior of `W`, have the left inverse `r` up to homotopy. For small `ε > 0` the map
`e(v, c) = (s(v) + εc, εv)` embeds `V × [−1, 1]⁵` into `W × [−1, 1]⁵`; this formula is also in aiXiv:2612.02318, Section 4. On the
image, the inverse of `e` is homotopic to the restriction of `(w, d) ↦ (r(w), 0)`. So by Borsuk's homotopy extension theorem it extends
to all of `W × [−1, 1]⁵`, and the image is a retract. The same works with `V` and `W` exchanged. The two products are compact ANRs of
dimension ten, each homeomorphic to a retract of the other, with the fundamental groups `U` and `U × G`, which are not isomorphic.

## How it was made

AI agents, directed by Sauers, found and formalized the proof and wrote all text. The AI systems used are not named here.
No human expert has reviewed this work.

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).

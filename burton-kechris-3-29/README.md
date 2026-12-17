# Treeability goes up under weak containment

Let a countable group Γ act on a probability space and preserve the measure. Suppose that one can draw edges between points of the same
orbit, in a measurable way, such that every orbit becomes a tree. Then the action is called *treeable*. Every free action of a free group
is treeable: take the edges of its Cayley graph. Many other groups, such as F₂ × ℤ, have no treeable free action (R. Pemantle and
Y. Peres, [*Nonamenable products are not treeable*](https://arxiv.org/abs/math/0404096), 2000).

An action *a* is *weakly contained* in an action *b*, written *a* ≼ *b*, if finitely many measurable sets of *a*, together with their
translates by finitely many group elements, can be imitated by sets of *b* with an arbitrarily small error.
P. Burton and A. S. Kechris asked in their survey
[*Weak containment of measure preserving group actions*](https://arxiv.org/abs/1611.07921) (in 2017;
quoted here from the version of 2019, Problem 3.29):

> Let a, b ∈ FR(Γ, X, μ), a ≼ b and assume that E_a is treeable. Is E_b treeable?

FR(Γ, X, μ) is the set of free actions, and E_a is the relation "in the same orbit of *a*".

**The answer is yes.**

**Why it is interesting.** A treeing makes the orbits look like those of a free group, and it gives the cost of the action
(D. Gaboriau). Whether there is one could depend on fine details of the action. The theorem says that only finite statistics matter: of
two free actions that imitate each other, both are treeable or none. For infinite Γ one free action lies below all others, by a theorem
of M. Abért and B. Weiss: the Bernoulli shift, that is, independent random labels on the elements of Γ, moved by Γ. So if the Bernoulli
shift is treeable, all free actions of Γ are. Burton and Kechris pointed this out. For hyperfinite actions the direction is the opposite,
from *b* to *a* (R. Tucker-Drob, Theorem 3.28 of the survey).

**Why it is true.** Let T be a treeing of *a*. Then *b* has graphs K that look like T in every finite window. They may have long cycles,
and here and there a connection is missing. They can be repaired because a tree has only one path between two points. On a larger space
over *b* there is a true treeing. Follow its paths along K: as there is only one path between two points, this gives the points definite
places in the universal cover of K. The universal cover is a tree, and contracting it onto these places gives a tree on the points
themselves, which in a finite window is almost K. Imitating this treeing in *b* gives a better K, and so on. The limit is a treeing of *b*.

## The theorem

`BurtonKechris329.problem_3_29`: let Γ be a countable group, and let *a* and *b* be free actions of Γ on standard probability spaces that
preserve the measure. If *a* is treeable and weakly contained in *b*, then *b* is treeable.

Free means that almost every point is fixed by no group element except 1. The two spaces may be different, and nothing is assumed about
ergodicity, generators or cost. No result from the literature is assumed.

## The proof

1. *Graphs that look like a treeing are close to a treeing.* Let T be a treeing of a free action of an infinite group, and let K₁, K₂, …
   be graphs on its orbits whose finite statistics tend to those of T. Nothing is assumed about how K_j lies relative to T. Then there are
   treeings T_j of the action such that the measure of the edges in which T_j and K_j differ tends to 0, for every finite set of group
   elements that label the edges.
   - Call an edge of T good if K_j joins its ends by a short path. Replace each good edge by such a path. In the universal cover of K_j
     this places every class of points that are joined by good edges, without contradiction, because T has no cycles.
   - Send each vertex of the cover to a nearest point of the class, and contract. This gives a tree on the class. It contains nearly all
     edges of K_j, because K_j has hardly any short cycles.
   - The other edges of this tree may be moved: their ends may slide along the edges of K_j. Nearly all of them get labels outside of the
     given finite set in this way. At the end put back the edges of T that are not good.
2. *A larger space.* Let K_j be graphs of *b* that imitate a treeing of *a*. The joint distributions of a point of *b* and of its graph
   K_j have a limit. This gives an action *z* that maps to *b* and has a treeing. Everything in *z* can be imitated in *b*, jointly with
   any finitely many sets of *b*.
3. *The limit.* Start with a treeing of *z*. Imitate it by a graph of *b*, and take a treeing of *z* close to this graph (step 1).
   Imitate this treeing by a graph of *b* close to the last one, and so on, with errors that add up to a finite sum. The graphs of *b*
   converge. The limit has no cycles, since a cycle would show in a finite window. It connects the orbits, since at every stage enough
   connections have been fixed.

## What this builds on

The question is from the survey by Burton and Kechris, and the notion of weak containment of actions is from Kechris's book. Treeings of
measured relations go back to S. Adams, and Gaboriau developed their theory together with the cost, which G. Levitt introduced.

* T. Tsankov observed the case in which *a* is a factor of *b*: a treeing can be pulled back along the factor map. Burton and Kechris
  report this before the problem; the argument is printed, for cost, in Kechris's book *Global aspects of ergodic group actions* (2010),
  page 78.
* M. Abért and G. Elek ([*The space of actions, partition metric and combinatorial rigidity*](https://arxiv.org/abs/1108.2147), 2011) and
  C. T. Conley, A. S. Kechris and R. D. Tucker-Drob (*Ultraproducts of measure preserving actions and graph combinatorics*, 2013) showed
  with ultraproducts: if *b* weakly contains *a*, then some action that is weakly equivalent to *b* has *a* as a factor. In both proofs
  this action also maps to *b*. With Tsankov's observation this gives the action *z* of step 2.
* For step 1 the nearest theorem that we know is by G. Elek (*Finite graphs and amenability*, 2012, Theorem 3): for hyperfinite graphs of
  bounded degree, equal finite statistics make two graphs close after a measure preserving bijection. Here nothing is hyperfinite; a known
  treeing of the same action takes that place.
* R. Tucker-Drob ([*Shift-minimal groups, fixed price 1, and the unique trace property*](https://arxiv.org/abs/1211.6395),
  Corollary 6.22) proved for a free action *a* that is weakly contained in *b*: if *b* is treeable or has finite cost, then the cost of
  *b* is at most that of *a*. There treeability of *b* is a hypothesis.
* I. Goldbring, B. Seward and R. Tucker-Drob
  ([*Existentially closed measure-preserving actions of approximately treeable groups*](https://arxiv.org/abs/2507.03195), 2025) study
  actions that weakly contain the action on a random tree. Step 2 is close to their Lemma 6.16, where the same limit is taken, and step 3
  has the same outline as their Proposition 6.17, which repairs approximate cocycles with errors that add up to a finite sum.
* B. Seward and R. Tucker-Drob ([*Borel structurability on the 2-shift of a countable group*](https://arxiv.org/abs/1402.4184)) proved a
  Borel version of the consequence for the shift: if the free part of the shift on 2^Γ has a Borel treeing, then so has every free Borel
  action of Γ.
* The consequence itself is Burton's and Kechris's, and it uses
  [*Bernoulli actions are weakly contained in any free action*](https://arxiv.org/abs/1103.1063) by Abért and Weiss (2011).

What is added here is step 1, and with it the passage from an imitation of a tree to a tree. Not opened: Levitt's paper, except for its abstract, the paper of Jackson, Kechris and Louveau named below, and the printed edition of Kechris's book;
we read the author's copy. Of Elek's paper only the statements were read. We claim no approval by anybody cited here.

## What can be used elsewhere

* `stability`: step 1 in full. Let an infinite countable group act freely, with a treeing T. For every finite set F of group elements and
  every ε > 0 there are finitely many statistics such that each measurable graph on the orbits that agrees with T in these statistics up to
  a small error differs from some treeing, on the edges with labels in F, by measure less than ε. In Lean this is stated for edges
  labelled by group elements; for a free action that is the same.
* `exists_statClose_of_weakIn`: if *a* is weakly contained in *b*, then for every countable family of measurable sets of *a* there is a
  family of sets of *b* with nearly the same statistics in a given finite window.
* `exists_extension`: if in addition *a* has a treeing, then *b* has an extension with a treeing in which every family of sets indexed by
  Γ can be imitated in *b*, in every finite window and up to a small error, jointly with a given family of *b*.
* `isForest_tree`, `gen_tree`: let S be a set of places in the Cayley tree of a free group. Join two points of S if some edge of the tree
  joins their cells, where each vertex belongs to the cell of a nearest point of S. With a choice of nearest points that is consistent
  along paths this is a tree on S. The argument is standard; it is close to the theorem that subrelations of treeable relations are
  treeable, by Gaboriau (2000, Théorème IV.4) and by S. Jackson, A. S. Kechris and A. Louveau (2002).
* `IsForest.move`, `gen_move`, `IsForest.replace`, `gen_replace`: in a forest an edge may be replaced by another edge between the same two
  sides.

## Scope

For actions that are not free the statement fails: the trivial action on [0,1] has the treeing without edges, and it is a factor of its
product with any free action of F₂ × ℤ, which is not treeable. The theorem does not say which groups have a treeable free action, and it
does not say that all free actions of a group are treeable once one is. The consequence for the Bernoulli shift is not part of the formal
proof.

AI agents, directed by Sauers, found and formalized the proof and wrote this text; no human expert has checked it. The AI systems used
are not named here. Released under the [Apache License 2.0](LICENSE).

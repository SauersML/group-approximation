---
rg: 2
id: disjoint-from-bernoulli-but-infinite-naive-entropy
kind: claim
title: Free groups have free weakly mixing actions with infinite naive entropy that are disjoint, with all their self-joinings, from every Bernoulli shift, and disjoint from all actions with completely positive Rokhlin entropy
distinct_from:
  zero-naive-entropy-is-disjoint-from-bernoulli-shifts: that shows that zero naive entropy implies disjointness from Bernoulli shifts, for every countable group; this shows that the converse fails.
  positive-naive-entropy-forces-finite-stabilizers: that is about the stabilizers of points; here the points have trivial stabilizers, and it is the characters that live in one block that have infinite ones.
---
Naive entropy `h(P) = inf_F H(P^F)/|F|` is defined in `zero-naive-entropy-is-disjoint-from-bernoulli-shifts`. All actions preserve a probability measure.

**Theorem.** Let `G` be a countable group with a nonabelian free normal subgroup. There is an action of `G` by automorphisms of a compact abelian group `X` (with Haar measure) such that:
1. some partition `P` of `X` into 4 sets has `h(P) >= log 2`; so the naive entropy of the action is infinite;
2. let `Y` be any action of `G` in which every element of infinite order acts as a weakly mixing transformation, for example a Bernoulli shift, or any mixing action. In every joining of `Y` with any number of copies of `X`, however these are joined with each other, `Y` is independent of all the copies of `X` together;
3. the action on `X` is essentially free and weakly mixing.

Moreover:

4. every essentially free ergodic factor of every joining of copies of `X` has zero Rokhlin entropy.

Suppose also that `G` has no elements of finite order except 1. Then:

5. `X` is disjoint from every action of `G` in which almost every point has a nontrivial stabilizer; so every nontrivial factor of `X` is essentially free;
6. if an ergodic action `Y` of `G` is not disjoint from `X`, then `Y` has a nontrivial essentially free factor with zero Rokhlin entropy.

**The groups.** Parts 1 to 4 apply to
- all nonabelian free groups, of finite or infinite rank;
- all free products `A * B` of nontrivial countable groups, except when `A` and `B` both have order 2: the kernel of `A * B -> A × B` is free of rank `(|A|-1)(|B|-1)`;
- the fundamental groups of closed orientable surfaces of genus at least 2, by their commutator subgroups, and `Aut(F_n)` for `n >= 2`, by the inner automorphisms;
- all countable acylindrically hyperbolic groups, so all hyperbolic groups that are not virtually cyclic, `Out(F_n)` for `n >= 3`, and most mapping class groups. By F. Dahmani, V. Guirardel and D. Osin (arXiv:1111.7048, Theorem 8.7) the normal closure of a suitable power of a loxodromic WPD element is free. It is not cyclic, since otherwise the group would be virtually cyclic.

**The printed question, with its definitions.** L. Bowen, *Zero entropy is generic* (Entropy 18 (2016) 220; the pages here are those of arXiv:1603.02621).
- Naive entropy (Definition 2, p. 22): for a partition `P` it is the infimum of `|W|^{-1}H(P^W)` over the finite `W ⊂ Γ`, and for the action it is the supremum over all partitions `P` of finite entropy. For nonamenable groups it is 0 or infinite (Theorem 7.1, p. 22).
- A joining (Definition 3, p. 23) is an invariant probability measure on the product of at most countably many actions, with the given marginals; it is a self-joining if all these actions are the same one. Two actions are disjoint (Definition 5, p. 25) "if the only joining between them is the product joining".
- Rokhlin entropy (Definition 1, p. 7) of an ergodic action is the infimum of `H(P)` over all generating partitions `P`. The definition does not ask that the action is free. For an action that is not ergodic it takes the entropy of `P` given the invariant sets.
- An action has completely positive Rokhlin entropy (Definition 4, p. 25) "if every nontrivial factor has positive Rokhlin entropy".

Theorem 8.1 (p. 25) is about an ergodic essentially free action `a` and these five properties: (1) "every essentially free factor of `a` has zero Rokhlin entropy"; (2) "`a` is disjoint from all Bernoulli shifts over `Γ`"; (3) `a` is disjoint from all actions with completely positive Rokhlin entropy; (4) "every factor of every self-joining (including infinite self-joinings) of `a` has zero Rokhlin entropy"; (5) "`a` has zero naive entropy". It says that (5) implies (4), (4) implies (3), and (2) implies (1), and that (3) implies (2) if `Γ` is sofic. Remark 3 (p. 25): "However when `Γ` is nonamenable, it is an open problem whether any or all of the implications above can be reversed." In the introduction (p. 5): "It is an open problem whether all of these properties are equivalent."

**What this answers.** Let `G` be a nonabelian free group, or any torsion-free group in the theorem. Take the list exactly as it is printed. Then `X` has the properties (1), (2) and (3), but not (5):
- (1) is part 4, and (2) is part 2;
- (3) is part 6. For an action with completely positive Rokhlin entropy is ergodic: otherwise it has a factor with two points on which `G` acts trivially, and this factor has Rokhlin entropy 0. And it has no nontrivial factor with zero Rokhlin entropy;
- (5) fails by part 1.

So (3) does not imply (5), and the five properties are not equivalent, not even for free groups, which are sofic. For the groups in the theorem that have torsion, `X` has (1) and (2), but not (5).

**Property (4), and how we read it.** Which of the two steps from (5) to (4) and from (4) to (3) cannot be reversed depends on the meaning of (4). Property (1) speaks of essentially free factors, property (4) of all factors. We could not reconcile (4) for factors that are not essentially free with the following example. Let `Z²` act on the full shift `S = {1,2}^Z` through a surjection `Z² -> Z`, and let `W` be an essentially free weakly mixing action of `Z²` with entropy 0. Then `W × S` is essentially free and ergodic, and it has zero naive entropy. Its factor `S` has Rokhlin entropy `log 2`, because the generating partitions of `S` are the same for `Z²` and for `Z`. The proof that (5) implies (4) (p. 26) uses Theorem 1.5 of B. Seward, *Weak containment and Rokhlin entropy* (arXiv:1602.06680, p. 3), and this theorem is stated for free actions. So we read (4) as "every essentially free factor of every self-joining (including infinite self-joinings) has zero Rokhlin entropy". This is our reading; it is not stated in the paper, and no human expert has confirmed it.
- With this reading `X` has (4), for every `G` in the theorem. This is part 4; for a factor that is not ergodic use that its ergodic components are factors of other self-joinings of `X`, because `X` is ergodic, and that the Rokhlin entropy is the mean of the Rokhlin entropies of the ergodic components (A. Alpeev and B. Seward, *Krieger's finite generator theorem for actions of countable groups III*, arXiv:1705.09707). So it is the step from (5) to (4) that cannot be reversed.
- If (4) is meant for all factors and `G` is a nonabelian free group, then `X` does not have (4), by the remark at the end of Section 6 of the proof, if one takes `E = G` there. Then it is the step from (4) to (3) that cannot be reversed.

**The other steps.** For some groups that are not sofic a Bernoulli shift has (1) and (3), but not (2) and not (5): `bernoulli-shift-disjoint-from-all-cpe-actions`. So there (1) does not imply (2), and (3) does not imply (2). For such groups it is close to print that the five properties are not equivalent; the sources are on that page. What the present page adds is the answer for free groups and the other groups above, and that (2) does not imply (5), for which we know no other example over any group. For sofic groups we do not know whether (1) implies (2), or whether (2) implies (3).

**What it means.** For an amenable group positive entropy always shows itself in a Bernoulli factor. Here the naive entropy is infinite, with one bound for all finite sets, and no joining with a Bernoulli shift sees it, not even after joining the action with itself. So "no relation to Bernoulli shifts" and "zero naive entropy" are two different ideas of determinism. The first is weaker, by `zero-naive-entropy-is-disjoint-from-bernoulli-shifts`.

**The idea.** A character of `X` with an infinite stabilizer cannot correlate with a Bernoulli shift. So we want a module in which every element has an infinite stabilizer, but in which finitely many elements still have many independent translates. Over `Z` this is impossible. Over a free group of infinite rank one can give each element a stabilizer of its own, by a new free generator. Each such step costs at most one dimension for each edge of a tree, and a finite tree has one edge less than it has vertices. So the bound "dimension at least `|F| + 1`" survives infinitely many steps. Inducing the module from a normal subgroup to `G` keeps what is needed.

**What we do not know.** Whether every group that is not amenable has such an action. Our proof says nothing about `SL_3(Z)`, whose normal subgroups are finite or of finite index, or about nonamenable groups without free subgroups.

**The nearest example in print.** H. Li and Z. Rong, *Combinatorial independence and naive entropy* (arXiv:1901.02657), Proposition 5.2: an action of the free group of rank 2 by automorphisms of a compact abelian group with positive naive entropy, but without orbit IE-pairs off the diagonal. So there, too, naive entropy is not seen by independence, in a topological sense. By their proof that action has the full shift over `R/Z` as a factor, so it is not disjoint from Bernoulli shifts.

**Status.** The proof is on the page `disjoint-from-bernoulli-but-infinite-naive-entropy-proof`, written on 2026-12-16. A second reader read it line by line and found it correct; the review is in `research-reviews/`. No human expert has read it, and there is no Lean version. It is complete except for these cited facts: naive entropy is 0 or infinite (Bowen), used only for the word "infinite" in part 1; Seward's factor theorem, used in parts 4 and 6; and, for the list of groups, the theorem of Dahmani, Guirardel and Osin.

**Search** (2026-12-16): this repository; the titles in the list of OpenAI's preprints (entropy, Rokhlin, naive, disjoint); the sources of Bowen's papers arXiv:1603.02621 and arXiv:1704.06349 and of P. Burton, *Naive entropy of dynamical systems* (arXiv:1503.06360); by the second reader also Section 5 of Li and Rong and the statements of arXiv:1804.05269; web searches. A separate search by somebody who had no part in the proof: the titles of the papers that cite Bowen's paper, the two papers of Burton and Bowen on this subject, Seward's arXiv:1602.06680, and Li and Rong; arXiv abstracts with "naive entropy" or "Rokhlin entropy"; zbMATH; DataCite. Not covered: MathSciNet, MathOverflow, the book of Kerr and Li. We found no earlier answer. This is not a priority claim.

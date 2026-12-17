---
rg: 2
id: pasting-without-rings-is-contractible-proof
kind: route
title: "Go to the highest direction in which something is ordered; there the decompositions are chains of down-closed sets"
target: pasting-without-rings-is-contractible
requires: []
---

**Theorem.** Let `K` be an augmented directed complex with a loop-free unital basis (R. Steiner, 2004), and let `mu` be a cell of `nu K` that is neither an atom nor an identity. Then the poset `Sd(mu)` of proper decompositions of `mu` is contractible.

This is the statement of Theorem 4.21 in T. Campion, arXiv:2311.00200, for loop-free complexes. The plan is Campion's: find the highest direction in which something is ordered, and reduce to it. To work with the maximal generators, and to match splittings with ordered partitions of them, is the idea of
C. Chanavat, arXiv:2603.22242, 2.8 and Proposition 2.18, for diagrams made of balls; it takes the place of Campion's Proposition 4.15. Here nothing has to be a ball. Loop-free means: in each direction `k`, the relation "`a` before `b`" below has no rings. For three atoms in a ring the statement fails (`ring-of-three-atoms-free-weak-not-strict`); for diagrams made of balls Chanavat had noted before that it can fail (Comment 2.53).

**What I am least sure of:** the least common refinement in step 1, and the remark at the end that compares with Campion's Definition 4.1.

## Setting
A cell `mu` of dimension `n` is a table of sums `mu_j^-`, `mu_j^+` of basis elements of dimension `j`, with `mu_n^- = mu_n^+`, boundary `d mu_(j+1)^(+-) = mu_j^+ - mu_j^-`, and `mu_0^(+-)` one point each. Composition `x #_k y` adds the entries above `k`. For a basis element `v`, `<v>` is its atom, and
`<v>_j` means `v` itself if `v` has dimension `j`. For `v, v'` of dimension above `k` write `v -> v'` **in direction k** if `<v>_k^+` and `<v'>_k^-` share an element. By Steiner's definition of a loop-free basis `<v>_k^-` and `<v>_k^+` share nothing. We also use **(M)**: no element occurs twice in any `mu_j^(+-)`
(A. Campbell, arXiv:2605.09427, Proposition 2.20, after S. Forest; a short proof follows Lemma 2).

*Maximal generators.* `V_n = mu_n`, and `V_j` = the common elements of `mu_j^-` and `mu_j^+` for `j < n`. Put `V_(>k)` = the union of the `V_j` with `j > k`. Let `r` be the largest direction in which two members of `V_(>r)` are related. From here on `r` is this number for `mu`, also when we speak of pieces of `mu`.
Lemmas 1 to 3 hold, with the same proofs, for every cell in which nothing is related in directions above `r`, whether or not something is related in direction `r`. We need this for the pieces of `mu`.

**Lemma 1.** For `j > r`: `mu_j^(+-)` is the sum of `<v>_j^(+-)` over all `v` in `V` of dimension `>= j`. Also `mu_r^+ - mu_r^-` is the sum of `<v>_r^+ - <v>_r^-` over `V_(>r)`. If no such `r` exists, `mu` is an atom or an identity.
*Proof.* Go down from `j = n`. Taking the boundary of the formula in dimension `j+1` gives `mu_j^+ - mu_j^- = S^+ - S^-` with `S^(+-)` the sums of `<v>_j^(+-)`. For `j > r` nothing is related in direction `j`, so `S^+` and `S^-` share nothing. Hence `mu_j^(+-) = S^(+-) + T` with the same `T >= 0`, and `T` is
the common part, `V_j`. If this goes on down to `j = 0`, where `mu_0^-` is one point, then, as each member of `V` contributes one point, `V` has a single element `v`, and `mu = <v>` (or `mu` is an identity).

**Lemma 2.** Let `r <= k < n`, and order `Q_k = V_(>k)` by the relation in direction `k`. The ways `mu = x #_k y` correspond to the down-closed subsets `I` of `Q_k`: the maximal generators of `x` above `k` are those in `I`, and `x_k^+ = g(I) := mu_k^- + sum over I of (<v>_k^+ - <v>_k^-)`. For `k > r` every subset is allowed.
*Proof.* Let `I` be down-closed. If some `w` had a negative coefficient in `g(I)`, a `v` in `I` would use up `w`; as `g(Q_k) = mu_k^+ >= 0`, some `v'` outside `I` would produce `w`. Then `v' -> v`, so `v'` is in `I`, a contradiction. So `g(I) >= 0`, and the table is a cell. Conversely let `mu = x #_k y`. As in Lemma 1, going
down from `n` to `k+1`, the entries of `x` and `y` are sums over complementary subsets `I` and `I'` of `Q_k`, and `x_k^+ = g(I)`. Suppose `v' -> v` through `w`, with `v` in `I` and `v'` not. Since `g(I) >= 0` and `v` uses `w`, either `w` is in `mu_k^-` or some `v''` in `I` produces `w`. Let `J` be the set of all elements below or
equal to `v'` (or `v''`). It is down-closed and contains nobody who uses `w`, because there are no rings. So `w` occurs twice in `g(J)`, against (M).

*Proof of (M).* It is enough to treat the top entry of a cell; for the others take the source or target. Suppose `b` occurs twice in it. Lemma 1 and the first half of Lemma 2 do not use (M), if `V` is read as a list with repetitions. Cut out the piece between `I = {everything strictly before b}` and `I` with both copies of `b`. In it
only the two copies are left above `r`, and they are not related in direction `r`. So for this piece the number `r` is smaller. Repeat until no `r` exists. Then `V` has one element, but it contains two copies of `b`.

**Lemma 3.** Let `mu = x #_i y` with `i < r`. Then `Q_k(mu)` is the disjoint union of `Q_k(x)` and `Q_k(y)` for every `k >= r`, and for `k = r` nothing in one is related to anything in the other.
*Proof.* The entries above `i` add up. As in Lemma 1, for `j > r` the common parts `T` add up, which is the first claim. If `v -> v'` in direction `r` through `w`, with `v` in `x` and `v'` in `y`, then `w` is in `y_r^-`, so in `mu_r^-`, or is produced by some `v''` in `y`. For the set `J` of all elements below or equal to `v` (or `v''`), `g(J)` again contains `w` twice.
The other case is the same. By the first claim, `x` and `y` again have nothing related above `r`, so the lemma can be repeated. A split in direction `i` can create new maximal generators, but only of dimension at most `i`, and later splits use only directions above `i`.

**Lemma 4.** For a finite poset `Q` that is not an antichain, the poset of down-closed subsets other than the empty set and `Q` is contractible. *Proof.* Let `m` be the set of minimal elements. Then `I >= I cut m <= m`, and all three are proper and non-empty.

## Proof of the theorem
A decomposition splits `mu` in direction 0 into a row, each piece in direction 1, and so on. `z <= s` means that `s` refines `z`. (Campion's Definition 4.1 takes the subcategories of the free category that contain `mu` and are isomorphic to an object of Theta, ordered by inclusion. That is the same: see the remark at the end.) Let `B` be the poset of proper decompositions that use only directions `<= r`, and `Y` the poset of those that use some direction `<= r`. Forgetting the splits in directions above `r` is right adjoint to the
inclusion of `B` in `Y`, so `Y` is equivalent to `B`.

**Step 1: it is enough that B is contractible.** Let `z` be a proper decomposition outside `Y`, so with splits only in directions above `r`. By Lemma 2 it is a nested family of ordered partitions of the sets `V_(>k)`, `k > r`. For `s` in `B`, with last pieces `mu_1, ..., mu_m`, the sets `V_(>k)(mu)` are the disjoint unions of the
`V_(>k)(mu_i)`, by Lemmas 2 and 3. Split each `mu_i` by the restricted partitions, leaving out empty blocks. This gives the least common refinement of `s` and `z`. *It refines `z`:* for `i <= r < k` the interchange law `(a1 #_k a2) #_i (b1 #_k b2) = (a1 #_i b1) #_k (a2 #_i b2)` puts the parts of the pieces together, and by Lemma 2 the result is the part of `mu` with the given subset. *It is the
least:* if `t` refines both, look at the pieces of `t` after its splits in directions `<= r`. As `z` has no such splits, `z` cuts each of these pieces in the directions above `r`, by the blocks of `z` restricted to it. So `t` refines the restricted partitions on each piece, hence on each `mu_i`. So `s -> (s and z together)` is left adjoint to forgetting, from the refinements of `z` in `Y` to `B`, and the refinements of `z` in `Y` form a poset equivalent to `B`. If `B` is contractible,
Quillen's Theorem A says that `Y -> Sd(mu)` is an equivalence, and `Y` is contractible.

**Step 2: B is contractible.** A decomposition `s` in `B` first splits in directions below `r`, into pieces `mu_t`, and then cuts each `mu_t` in direction `r` into `m_t` parts, where `m_t = 0` if `mu_t` has dimension `<= r`. Let `E` be the set of `s` with some `m_t >= 2`.
- *Only direction r.* These `s` are the chains of proper down-closed subsets of `Q_r`, a contractible poset by Lemma 4, since `Q_r` is not an antichain by the choice of `r`.
- *E is contractible.* For `s` in `E`, the decompositions in direction `r` alone that are coarser than `s` are given by a cut in each `mu_t`: chains of proper down-closed subsets of a disjoint union of chains of lengths `m_t`. As one `m_t >= 2`, this is contractible by Lemma 4. By Quillen's Theorem A, `E` is equivalent to the poset before.
- *From E to B.* Let `c` be in `B` but not in `E`. Among the refinements of `c` in `E` take those with the same splits below `r` as `c`. They are the join, over the pieces `mu_t` of `c`, of the posets of chains for `Q_r(mu_t)`. By Lemma 3 `Q_r(mu)` is the disjoint union of the `Q_r(mu_t)` with no relations between them, so one of them is not
  an antichain, its factor is contractible (Lemma 4), and so is the join; empty factors do no harm. The same argument with chains of lengths `m_t` shows that every refinement of `c` in `E` has a contractible poset of such refinements below it. So the refinements of `c` in `E` form a contractible poset, and `E -> B` is an equivalence.

## Remark: the same poset as Campion's
Let `theta` be a subcategory of the category generated by the closure of `mu` (all generators that occur in `mu` or as faces of such), containing `mu`, isomorphic to an object of Theta, with top cell `t`. *Then `t = mu`.*

*First: each generator `e` of dimension `j` in the closure of `mu` lies in a `j`-cell with the same `(j-1)`-source and `(j-1)`-target as `mu`.* For the entries of `mu` this is clear. Otherwise `e` is a face of a generator `e'` of dimension `j+1`, and going down from `mu` we may assume that `e'` lies in such a `(j+1)`-cell `c`. Let `I` be the set of members of the top entry of `c`
strictly before `e'` in direction `j`. As `I` and `I` with `e'` are down-closed, `g(I)` and `g(I with e')`, formed in `c`, are such `j`-cells; the first contains the source faces of `e'`, the second its target faces.

If `t` is not `mu`, take the lowest direction `k` in which they differ, say at the source. Then `theta` contains a `(k+1)`-cell, not an identity, that ends at the `k`-source of `mu`. In its top entry take a generator `u` that comes before no other one there in direction `k`. What `u` produces is not used up, so `u` produces some `w` of `mu_k^-`. By the first part
`u` lies in a `(k+1)`-cell with `k`-source `mu_k^-`, and there the set of those before or equal to `u` gives `w` twice, against (M). (For torsion-free complexes one can also quote S. Forest, arXiv:1903.00282, Theorem 3.1.21: a cell is determined by its closure.)

*A decomposition is determined by its pieces*, that is, the maps from objects of Theta that send no arrow to an identity are injective: if `x #_i y = x' #_i y'` over the same middle with `x`, `x'` different, then `x #_i y'` or `x' #_i y` contains a generator twice.

## What follows, and what is in print
Z. Sun (*Counterexamples to homotopical pasting for positive polygraphs*, Zenodo 25218849, 15 December 2026) has the exact condition for a class of arrays of dimension 4 (Theorem 4.1), and in Lemma 4.3 our Lemma 4, with a slightly different contraction; we saw it after writing this proof.

- **Theorem A of arXiv:2311.00200 for loop-free complexes**: the theorem above.
- **Theorem B for loop-free complexes**: section 5 of that paper derives it from the contractibility of `Sd(mu)` for all composite cells and general facts; it uses section 4 only through Definition 4.1 and Theorem 4.21, not through the lemmas before it. One AI reader has read 5.3 to 5.11 line by line. One point needs a remark, unrelated to rings: Lemma 5.8 uses Corollary 5.5, which
  assumes Theorem B for proper subcomplexes of diagrams of objects of Theta. Do these first, by the number of cells: without a composite largest cell Lemma 5.4 is enough, and with one the diagram is itself an object of Theta, where Proposition 5.2 applies.
- **Orientals, cubes with the Gray product, objects of Theta**: they have no rings, because all generators can be ordered so that each comes after its source faces and before its target faces (strongly loop-free; Steiner 2004, Proposition 3.7). So the theorem covers them.
- **Orientals and semi-simplicial sets, in print**: C. Chanavat, arXiv:2603.22242, Theorems 2.52 and 3.17, Corollary 3.27, with later parts of Campion's argument. For orientals also Y. Maehara, *Orientals as free weak omega-categories*, arXiv:2102.09736, by another method. Semi-simplicial sets can have rings, so for them only Chanavat's theorem applies.
- The theorem above is not contained in Chanavat's: an atom from `a #_0 b` to `a' #_0 b'`, where the two sides share the middle point, is loop-free but not a ball.
- **The proof gives more** (remark of a reader): (M) needs only that generators of equal dimension have no rings one dimension down (Campbell), and otherwise the absence of rings is used only among the maximal generators of `mu`, in directions `>= r`. The ring of three atoms satisfies everything but this last condition. (In this generality "`mu` is the
  largest cell" has to be part of the definition of a decomposition.)
- **Without a condition on rings**: false, Z. Sun, *Failure of homotopical pasting for regular 4-polygraphs*, Zenodo 25337574, 17 December 2026, section 7, and `ring-of-three-atoms-free-weak-not-strict`.

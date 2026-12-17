---
rg: 2
id: locally-finite-by-nilpotent-borel-actions-hyperfinite
kind: claim
title: Every Borel action, free or not, of L wr Q with L locally finite and Q locally virtually nilpotent, for example of Z/2 wr Z^2, has a hyperfinite orbit equivalence relation
distinct_from:
  borel-amenable-iff-measure-hyperfinite: that is about hyperfiniteness outside a null set for each measure; this is about hyperfiniteness at every point, for certain groups.
  borel-structurability-invariants-are-bernoulli-base-blind: that is about invariants of free Borel actions of one group; this proves that all Borel actions of certain groups are hyperfinite.
---
**Status.** Proved by hand on 2026-12-16. The proof is on the page `locally-finite-by-nilpotent-borel-actions-hyperfinite-pf`. A second reader has checked every line and found it correct (the review has the name of the proof page). There is no Lean proof.

**The question behind it.** In 1984 B. Weiss asked whether the orbit equivalence relation of every Borel action of a countable amenable group is hyperfinite, that is, an increasing union of Borel equivalence relations with finite classes. The English Wikipedia page "Hyperfinite equivalence relation" (revision 1351515966 of 28 April 2026) calls this "still an open problem". This page does not settle it. It settles it for a class of groups that contains `Z/2 wr Z^d` for all `d`, and for all their actions.

## Statement

Let `Γ` be a group with a finite symmetric generating set `S` that contains 1, let `|g|` be the word length and `B(n)` the ball of radius `n`. Let `N` be a normal subgroup of `Γ` that is locally finite, let `Q = Γ/N`, and let `B_Q(n)` be the image of `B(n)`. Then `N ∩ B(n)` generates a finite group; let `h(n)` be its order. Let `log* m` be the number of times one has to take `log_2`, starting from `m`, to come to a number at most 1.

**Theorem 1.** Suppose that `Q` has polynomial growth and that `liminf log* h(n) / n = 0`. Then there is a number `D` such that every Borel action of `Γ` on a standard Borel space, free or not, has Borel asymptotic dimension at most `D - 1`. In particular its orbit equivalence relation is hyperfinite. If `|B_Q(n)| <= a n^b` for all `n >= 1`, then `D = 5^(b+1)` will do. (Finite Borel asymptotic dimension equals the ordinary asymptotic dimension of the graph, by Theorem 4.2 of arXiv:2009.06721. So for free actions it is that of `Γ`, which is at most that of `Q`, and it is exactly `d` for `Z/2 wr Z^d`.)

**Theorem 2.** Let `Γ` be a countable group that is the union of an increasing sequence of finitely generated groups as in Theorem 1. Then every Borel action of `Γ` has a hyperfinite orbit equivalence relation. This holds for the following groups. Here `Q` is a countable group whose finitely generated subgroups are virtually nilpotent, for example any countable abelian group.

1. `L wr Q`, and more generally `L^(Y) ⋊ Q`, for every countable locally finite group `L` and every countable `Q`-set `Y`. (`L^(Y)` is the group of finitely supported functions from `Y` to `L`, and `L wr Q` is the restricted wreath product.)
2. `FSym(Y) ⋊ Q`, where `FSym(Y)` is the group of permutations of `Y` that move finitely many points.
3. Every countable group `Γ` with a normal abelian torsion subgroup `N` such that `Γ/N` is isomorphic to `Q`.
4. Every countable group `Γ` with a normal soluble subgroup `N` of finite exponent such that `Γ/N` is isomorphic to `Q`.

**What was known.** The case `Q = Z` is close to print. The weight is on larger `Q`, already on `Z/2 wr Z^2`.
- `N = 1`: all Borel actions of groups of polynomial growth and of locally nilpotent groups. S. Jackson, A. Kechris and A. Louveau; S. Gao and S. Jackson; S. Schneider and B. Seward (arXiv:1308.5853); C. Conley, S. Jackson, A. Marks, B. Seward and R. Tucker-Drob, *Borel asymptotic dimension and hyperfinite equivalence relations* (Duke Math. J. 172 (2023), arXiv:2009.06721), Corollaries 5.5 and 1.12.
- `Q = Z`, free actions: `Z/2 wr Z` is covered by Theorem 6.4 of arXiv:2009.06721.
- `Q = Z`, all actions: we did not find it stated. In August 2026 J. Grebík, A. Marks, V. Rozhoň and F. Shinko (arXiv:2608.22565) wrote that for `Z/2 wr Z` it "is left open whether all (in particular non-free) Borel actions of that group are hyperfinite". But it follows quickly from the theorem of F. Shinko, F. Weilacher and J. Yu on commuting maps of the same month (arXiv:2608.18439, Theorem 1.5) for `Z/2 wr Z`, and with R. Wang, arXiv:2609.17177, Corollary 1.2, and Theorem 7.3 of arXiv:2009.06721 for `L wr Z` and for torsion abelian kernels. See "Another proof" on the proof page.
- For quotients such as `Z^2` we know of no earlier proof, even for free actions. Theorem 6.4 of arXiv:2009.06721 does not apply to `Z/2 wr Z^2`: below the top it allows locally finite factors only if they are increasing unions of finite characteristic subgroups. The authors write that "a different method would be needed" for the others, because their packing lemma fails for many locally finite groups.
- A. Kriebel, *Generic Cantor actions of Z wr Z are hyperfinite* (Zenodo 23356963, October 2026), is about generic actions of another group. One of its theorems allows stabilizers, but assumes an equivariant map to the profinite integers.
- Searched on 2026-12-16: arXiv, DataCite with Zenodo, OpenAlex, the papers that cite arXiv:2009.06721, 2608.18439 and 2608.22565, and several collections of recent results. Papers were judged by title, abstract and key words, and MathOverflow could not be searched.

**The idea.** On a graph of polynomial growth one builds clusters from a Borel colouring with finitely many colours. The group `Γ` has exponential growth in general, but modulo a finite subgroup `H` of `N` it looks like `Q` inside a ball. So we colour the `H`-orbits. Two things go wrong: `H` is not normal, so every step of the construction loses a little of the invariance under `H`; and the number of colours depends on `H`. The second loss is small. Colours can be reduced from `C` to a constant in about `log* C` steps (N. Linial's method from distributed computing). So `H` can be chosen so large that it outlives the whole construction. Points with a stabilizer need no extra care, because "different" is replaced everywhere by "in different `H`-orbits".

## Attempts

**A single graph cannot decide hyperfiniteness.** We hoped to reduce Weiss's question to a question about one colouring: *does every locally finite Borel graph inside the relation have a Borel colouring with finitely many colours whose one-coloured connected pieces are finite?* If all these graphs have such a colouring, the relation is hyperfinite. But this condition is much too strong.

*A countable Borel equivalence relation `E` on `X` has this property for all locally finite Borel graphs `G ⊂ E` if and only if it is smooth, that is, has a Borel set that meets each class in exactly one point.*

*Proof.* Let `E` be smooth and `G ⊂ E` locally finite. The connectedness relation of `G` is smooth too. Choose a point in each connected piece in a Borel way, and colour the other points by the parity of their distance from it. A one-coloured connected set lies in one sphere, which is finite. Now let `E` be not smooth. On the space of infinite sets of natural numbers join `A` with `A` without its least element. This graph is locally finite, and its connected pieces are the classes of "equal up to finitely many elements", a hyperfinite relation. By the theorem of Galvin and Prikry, for every Borel colouring with finitely many colours there is an infinite set all of whose infinite subsets have the same colour. So there is an infinite one-coloured path. By the theorem of Harrington, Kechris and Louveau there is an injective Borel map to `X` that carries this relation into `E`. The image of the graph is a locally finite Borel graph in `E` without a colouring of the kind we want. ∎

The graph on infinite sets is an example in arXiv:2009.06721 (there for infinite Borel asymptotic dimension). So any proof for amenable groups has to use graphs with uniform bounds, as Theorem 1 does.

**Where the proof stops.** For `Z wr Z` the subgroup `N` is a free abelian group of infinite rank. There is no finite `H_T`, and Step 1 of the proof has no finite number of colours. With boxes in place of subgroups the invariance that the proof keeps from step to step holds only outside a small set of points, and we do not see how to control these points everywhere. If `Q` has exponential growth, the choice of `k` in the proof fails; then the clusters have to be built in another way. For polycyclic `Q` this is done in `borel-actions-over-polycyclic-quotients-hyperfinite`.

**Fast growth.** We do not know whether the condition `liminf log* h(n)/n = 0` is needed.

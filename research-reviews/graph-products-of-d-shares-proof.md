VERDICT: correct
REVIEWER: ga-inclusions-ref-9
PROVER: fb-book, ga-inclusions

This review describes the final version (shasum):

- `e08c3071bcea875d7b9a2e91361b2c9500d8affc` T12-claim.md (`graph-products-of-d-have-shares-zero-or-one-over-k`)
- `7b647a3db7b37392e41cd0d20d4e1d103b47572a` T12-proof.md (`graph-products-of-d-shares-proof`)

The first version had the shasums `7315f4c91e38ad380ebf62a61e27cf60610dd6bc` and `ca8b7212523db3d76d54860863624b0777c1d9fb`; all differences were read.

The existence of `D` (Sandhu and Thom, arXiv:2610.24836, Corollary B) and the background claim `copies-of-a-hyperbolic-group-are-logarithmically-apart` are taken as correct. Part 4 of that claim, `c(D * D | D) = 1`, uses the theorem of Baumslag, Myasnikov and Remeslennikov.

## What was checked

All by hand.

**The element `w`.** Written out, `w = (x,1) . a . (1,y) . a^(-1) . (x^(-1),1) . a . (1,y^(-1)) . a^(-1)`. These are eight elements `!= 1` alternately from the factors `D^2` and `D` of the free product, so `w != 1`.

**Every homomorphism `B -> D` kills `w`.** If it is trivial on the first factor of `D^2`, then `(x,1)` goes to `1`. If it is trivial on the second, then `a (1,y) a^(-1)` goes to `1`. In both cases the commutator goes to `1`. It cannot be nontrivial on both: the images commute, and each is a nontrivial quotient of `D`, so not sofic, so not abelian, while centralizers in `D` are cyclic. For `D^m` and for direct sums use the coordinates. Correct.

**From homomorphisms to imitation.** `B` is finitely presented. It is its own sofic radical, since a homomorphism to a sofic group kills each of the three copies of `D` that generate it. By Theorem 2 of the background claim there is, for `eps < c`, at least one map `f`, multiplicative on `F`, with `f(w) != 1`. As `F` contains the prefixes of the relators, the images of the generators satisfy the relators, and the homomorphism defined by them agrees with `f` at `w`. Correct.

**Part 1.** Induced subgraphs give subgroups of a graph product. So `B` is a subgroup of `D^Y`, and `D^Y <= H` would give `B <= H`, by transitivity. The final version says this. Correct.

**The classification of graphs.** If no three vertices span exactly one edge, "equal or not joined" is transitive, by the argument given. Conversely, in a complete multipartite graph three vertices span `0`, `2` or `3` edges. So the two cases exclude each other. Graphs with one or two vertices are in the second case. Correct.

**The share, from above.** One vertex from each part gives `D^k` inside `D^Y`. By the product rule `c(D^k | D) >= c(D^k | D^Y) c(D^Y | D) = c(D^Y | D)`, so `c(D^Y | D) <= 1/k`. The inequality goes in the right direction.

**The share, from below** (rewritten in the final version, and checked again).
- *Free products of `n` copies.* The kernel of `D * D -> D` that kills the first factor and is the identity on the second is the normal closure of the first factor. It is the free product of the conjugates of the first factor by the elements of the second. As `D` is infinite, these are infinitely many. So the free product of `n` copies of `D` is a subgroup of `D * D`, and it is below `D` in one piece by the required claim and transitivity.
- *Models.* A model of `P_j` for the projection of `F`, with defect at most `eps` and share at least `1 - eps`, exists by the definition of `<=_1`. Copies of a model have the same defect and the same shares, so all `V_j` can be given the same size, for example the least common multiple of the sizes.
- *Disjoint union.* The model of `p_j` acts on `V_j`, with labels in the one group `D`. For two elements of `F` the defect is the mean of the `k` defects, so at most `eps`. An element `!= 1` of `F` has a component `p_j != 1`, which lies in the projection of `F`. It is not trivial at a share at least `1 - eps` of `V_j`, so at a share at least `(1 - eps)/k >= 1/k - eps` of all points. This is what the definition of the share asks for. Correct.

**Examples.** No edges: `k = 1`, share `1`, in agreement with `c(D * D | D) = 1`. A complete graph on `k` vertices: share `1/k`, in agreement with `c(D^k | D) = 1/k`. A square: `(D * D) x (D * D)`, share `1/2`. A path with four vertices and an edge with a separate vertex: share `0`.

**Part 3.** `D^2 * D^2` contains `D^2 * D`, which is not below `D^2`, by the case `m = 2`. `D` and `D^2` have the same degree for `<=`. `D * D <= D` holds and `D^2 * D^2 <= D^2` does not. So "`G * G` is below `G`" does not depend only on the degree. If the degree of `G * G` were determined, then `D^2 * D^2` would be below `D * D`, so below `D`, so below `D^2`. Correct.

**The last sentence of the claim.** "In part 3 the groups `D` and `D^2` have different degrees for it" is right: `c(D^2 | D) = 1/2`, so `D^2` is not below `D` in one piece. So part 3 says nothing about `<=_1`, and the open question is stated correctly.

## Required changes

None.

## Changes made after the first reading

All were recommended by the referee.

- A paragraph "What is known": the mechanism of part 1 is known for free groups. H. Wilton, *Residually free 3-manifolds*, arXiv:0802.0883, Lemma 1.8: if `B` is not fully residually free and `A != 1`, then `A * B` is not residually free, with the witness `[b_1, [b_2, a]]`, where every homomorphism from `B` to a free group kills `b_1` or `b_2`. He refers to Theorem 6 of B. Baumslag, *Residually free groups*, Proc. London Math. Soc. 17 (1967). The paragraph quotes this correctly.
- The lower bound in part 2 is taken from the required claim alone.
- Part 1 of the proof names transitivity.

## Changes still open

None.

## Prior art

One search on 2026-12-16 with the built-in web search:

- graph product of copies of a torsion-free hyperbolic group G residually G, commutative transitive, complete multipartite graph, free product of direct products not fully residually G

No page states the criterion for graphs or the shares. The closest source is the paper of Wilton named above; its Lemmas 1.8 and 1.9 were read. The paper of Baumslag was not read. This is a short search, not a proof of novelty.

## Weakest point

The proof is short and complete, given the background claims. It depends on Theorem 2 of the claim on the imitation order, which turns "every homomorphism kills `w`" into "not below". This works because `B` is finitely presented and is its own sofic radical.

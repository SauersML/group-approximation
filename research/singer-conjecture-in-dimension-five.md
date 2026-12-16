---
rg: 2
id: singer-conjecture-in-dimension-five
kind: claim
title: "Singer conjecture in dimension five: all L2-Betti numbers of a closed aspherical 5-manifold vanish"
root: true
distinct_from:
  singer-conjecture-fails-in-dimension-seven: that is a reported counterexample in dimension seven; it gives nothing in dimension five.
---

Let `M` be a closed manifold of dimension five with contractible universal cover. **Conjecture** (a case of Singer's): `b_i = 0` for all L²-Betti numbers of `M`.

**In one sentence.** Measured per sheet of the universal cover, such a space has no holes at all.

**Not continued.** We collected the status and tried several things on 16 December 2026. The longest attempt, a five-dimensional manifold for Peng's groups, was stopped the same day; see the second point under Attempts. The question is open, as far as we found.

## Status on 16 December 2026

| Dimension | Singer: only the middle degree can be nonzero |
|---|---|
| at most 3 | known (Davis and Okun, [arXiv:math/0102104](https://arxiv.org/abs/math/0102104), introduction) |
| 4 | proved, also for finite aspherical Poincaré complexes (OpenAI, 25 September 2026) |
| **5 and 6** | **open, as far as we found** |
| 7, 9, 11, ... and 14, 16, ... | reported false (Peng, 15 December 2026), see `singer-conjecture-fails-in-dimension-seven` |
| 8, 10, 12 | not covered by that report |

- On Peng's paper, the record on hexagonmath.org says: "Primarily AI-generated text. Human understanding: no parts". It is not refereed. We use it here as a report, not as an established result.
- In even dimension `2k` Singer's conjecture implies Hopf's: `(-1)^k χ(M) ≥ 0`. A counterexample to the first need not be one to the second. Hopf's is open from dimension six on; see [[closed-aspherical-manifolds-have-hopfs-sign]].
- Searched: the titles of OpenAI's manuscripts, title lists of 2026 from the DataCite registry, about eleven web searches read as excerpts. These searches missed Peng's paper, which another agent of this project found on hexagonmath.org. So they are no strong evidence for "open".

## Why one group could decide it

Okun and Schreve ([arXiv:1407.1340](https://arxiv.org/abs/1407.1340)) show that the conjecture, in all dimensions together, is equivalent to this: if a group `G` acts properly and cocompactly on a contractible `m`-manifold, boundary allowed, then `b_i(G) = 0` for `i > m/2`. Peng's counterexample is of this kind.

For reflection manifolds there is a finite form (Davis and Okun). For a flag complex `A` let `W_A` be its right-angled Coxeter group. In dimension five the conjecture for these manifolds says: if `A` is a full subcomplex of a flag triangulation of the 4-sphere, then `b_i(W_A) = 0` for `i > 2`. In the numbering of Davis and Okun this is `V(5)`; they prove `V(n)` for `n ≤ 4`.

**This finite form is settled, if a new theorem holds.** It was proved twice within three days: by S. Choi, *Singer vanishing and Gal's conjecture* ([arXiv:2612.19833](https://arxiv.org/abs/2612.19833), 12 December 2026), and by A. Gupta, *Tate squares, Singer vanishing and Gal's conjecture* ([Zenodo](https://doi.org/10.5281/zenodo.25208164), 14 December 2026). Both used AI for the mathematics and the text, and neither paper is refereed. The theorem (Choi, Theorem 1.1; Gupta, Theorem 1.2) says: if a finite aspherical complex has Poincaré duality of dimension `r` modulo 2, and a subgroup of finite index in its group embeds in a right-angled Artin group, then its L²-Betti numbers vanish outside degree `r/2`. This contains the reflection manifolds of all flag spheres, in every dimension. The statement on full subcomplexes is contained in Choi's Corollary 4.8; it also follows from the theorem with Davis and Okun, Theorem 9.3.1. So a counterexample in dimension five needs another kind of group. One AI agent followed Gupta's proof line by line and found no error; it did not check the older facts on division rings that are quoted there. In Choi's paper it read only the statements and the proof of Corollary 4.8. The method is written out in [[l2-betti-numbers-when-the-nerve-is-a-manifold-proof]].

**Manifolds that can be cut into contractible pieces.** By [[singer-conjecture-for-manifolds-with-a-hierarchy]] the conjecture holds in every dimension, so also in dimension five, for closed aspherical manifolds that can be cut in finitely many steps into contractible pieces, along hypersurfaces whose lifts to the universal cover are contractible, if the fundamental group is virtually residually torsion-free nilpotent. The proof uses the method of Choi and Gupta, as above. The step for groups that act on trees is also in Choi's paper (Lemma 3.3), which is earlier. Our proof was checked by AI agents only.

## Attempts

The first attempt is about the finite form, the others are about all manifolds.

- **Too many triangles in the 4-sphere.** Dead: by the theorem of Choi and Gupta above, if it holds, and for coloured complexes also by our own argument in the next section. Let `A` be a flag 2-complex with `V` vertices, `E` edges and `F` triangles, a full subcomplex of a flag 4-sphere, with `b_1(W_A) = 0`. If `F > 2E - 4V + 8`, then `b_3(W_A) > 0`, and the conjecture fails in dimension five. The condition `b_1 = 0` is needed: the cone over a hexagon has `V = 7`, `E = 12`, `F = 6`. A random search, two runs of three seconds with at most 24 vertices, found no such complex; that is almost no evidence. Nothing we know produces a candidate.
- **A group with a large top L²-Betti number and a thin model.** This was a plan of ours, and Peng has carried it out. He finds groups with a finite `k`-dimensional classifying space, `k`-th L²-Betti number as large as one likes, and cohomological dimension at most `k - 1` over the field with two elements, for every `k ≥ 3`. For `k = 4` they have seven-dimensional manifold models. A five-dimensional model for `k = 3` would settle dimension five: a compact aspherical PL 5-manifold with boundary and positive third L²-Betti number can be closed up by reflections. His thickening theorem as stated does not cover this case. We tried it and **stopped**. What we found, by hand:
  - *How far his proof goes.* The 2-skeleton is thickened to a 5-manifold with boundary `Z`, a closed 4-manifold. The 3-cells must be attached along disjoint embedded 2-spheres in `Z`. His formula makes all intersection numbers of these spheres zero, with coefficients in the group ring. The last step fails: the Whitney discs need not be embedded, and they meet the spheres. (Read separately by three AI agents, one of them without knowing our result.)
  - *First reason to stop: no dual spheres.* Freedman's theorem on embedding discs in 4-manifolds asks for dual spheres. Here they cannot exist, whatever the group is: they would give the boundary map from 3-chains to 2-chains a left inverse over the integral group ring, and then the third L²-Betti number would be zero. Modulo every power of two they do exist.
  - *Second reason: the same step is false in the simplest case.* G. Avramidi and T. T. Nguyen Phan ([arXiv:2105.10984](https://arxiv.org/abs/2105.10984), the section on octahedralizations) glue a disc to a circle by an odd degree `k > 1`, triangulate finely enough and double every vertex. The resulting 2-complex has no obstruction modulo 2, and still it does not embed in the 4-sphere piecewise linearly. For close relatives they find immersions for which Milnor's invariants vanish up to any given order, and there is no embedding. So removing one obstruction after the other proves nothing here. This does not show that Peng's complexes have no five-dimensional model.
  - *The next obstruction.* It is the triple invariant of R. Schneiderman and P. Teichner ([arXiv:math/0008048](https://arxiv.org/abs/math/0008048)). By our reading it lies in the coinvariants of the third exterior power of `H³(G; Z[G])`. We did not compute it.
  - *With extra spheres it works, and says nothing.* After adding a finite number of 2-spheres to the 3-complex one gets a 5-manifold, with an old trick of R. Norman (1969). It is not aspherical. Removing the extra spheres meets the same obstruction.
  - *Poincaré complexes instead of manifolds are not easier.* The boundary would need a larger group than `G`: the kernel, made abelian, is `H³(G; Z[G])`, which is not zero.
  - *Dead, as far as we see: surfaces instead of spheres.* One can make the attaching spheres disjoint by giving them handles, and glue in 3-manifolds bounded by these surfaces. If the loops on the surfaces are trivial, every handle brings back an extra 2-sphere. If they are made nontrivial, the third L²-Betti number is lost.
  - *What would reopen it.* Avramidi and Nguyen Phan ask whether the complex above embeds after a surface of some genus is added to the disc. A yes would be a new way in.
  - *What it rests on.* The groups come from Peng's preprint and from OpenAI's group ring with a one-sided inverse. As far as we know, nobody outside has checked either of them. (OpenAI's list names a Lean proof for the second; we did not run it.) J. R. Klein's work on Poincaré thickenings (arXiv:2612.17700, cited by Peng) starts in dimension six, so it does not cover this case; we have read its statements, not its proofs.
- **Dimension eight with Peng's groups. Not continued.** We thought of pushing the four-dimensional classifying space off itself inside Peng's 7-manifold, where the first obstruction would vanish if `H⁴(G; Z[G])` had no elements of order two. For Peng's groups it always has some (argued by hand, read by nobody), so this easy way is closed; that does not show that the obstruction is nonzero.
- **Hopf in dimension six by a flag 5-sphere with negative third gamma number** (Charney and Davis; Gal, [arXiv:math/0501046](https://arxiv.org/abs/math/0501046)). Dropped before any search. Choi (Theorem 1.2) and Gupta (Theorem 1.1) prove that all gamma numbers of flag spheres are nonnegative. If that holds, there is no such sphere. We did not check this part of either paper.
- **A proof modulo 2 for reflection manifolds.** One plan was begun and stopped before its first test. Nothing is known about whether it works.

## Coloured complexes give no counterexample

**Lemma.** Let `k ≥ 1`, and let `A` be a `k`-dimensional simplicial complex whose vertices have `k+1` colours, all different on each simplex. Suppose that van Kampen's class of `A` modulo 2 is zero, for example because `A` lies in a `2k`-sphere. Let `K = F_2(p_v, q_v)`, with two variables for each vertex, and `x_v = (p_v, q_v)`. If `z` gives each `k`-simplex an element of `K` so that `Σ_v z(r+v) x_v = 0` in `K²` for each `(k-1)`-simplex `r`, then `z = 0`.

*Proof.* Order the vertices of each colour. Write `s_j` for the vertex of colour `j` in `s`, and `[a,b] = p_a q_b + q_a p_b`.

1. Give the pair `{s,t}` of `k`-simplices the value `z_s z_t Π_j [s_j,t_j]`. It is zero unless `s` and `t` are disjoint, because `[a,a] = 0`. By the condition on `z` this is a cycle on pairs of disjoint simplices.
2. Van Kampen's class is represented by the cochain that is 1 on `{s,t}` exactly if `s_j < t_j` for all `j`, or `t_j < s_j` for all `j`. To see this, send a point of `A` to its colour weights and its weighted positions, and count the pairs of points whose difference has all weights 0 and all positions equal and negative.
3. So the class has the value `Q(z) = Σ z_s z_t Π_j [s_j,t_j]` on the cycle, summed over the pairs with `s_j < t_j` for all `j`. By assumption `Q(z) = 0`.
4. For each colour, the matrix with entries `[a,b]` for `a < b` and 0 otherwise is the sum of the diagonal matrix `p_a q_a`, the matrix `p_a q_b`, and a symmetric matrix with zero diagonal. Multiply out. Terms with a factor of the second kind vanish by the condition on `z`. Of the rest, terms with a factor of the third kind are symmetric with zero diagonal, so they give 0 in characteristic 2. Hence `Q(z) = Σ_s z_s² Π_j p_(s_j) q_(s_j)`.
5. The products in the last sum are different square-free monomials, so they are linearly independent over `K²`, the field of squares. So `z = 0`. ∎

**Consequence.** If `A` is also flag, then `b_(k+1)(W_A) = 0`, modulo 2 and over `Q`. The argument is our reader's. Let the vertex `v` of colour `j` act on the `j`-th factor of `K² ⊗ ... ⊗ K²` (`k+1` factors) by `x ↦ x + [x_v,x] x_v`. The solutions `z` of the lemma are the homology of `W_A` in degree `k+1` with these coefficients, so it is zero. The commutator subgroup `C` of `W_A` has a finite 2-group as quotient, so the same holds for `C`. As `C` is residually torsion-free nilpotent, this passes to the skew field of its group ring, and there the coefficients only multiply dimensions by `2^(k+1)` (this step uses the universality of that skew field, quoted from memory). Zero modulo 2 implies zero over `Q` (arXiv:2610.02723, introduction).

So a flag 2-complex with three colours cannot refute the conjecture in the way above. The same holds if it has three colours after one vertex `v` is removed: double the rest along the link of `v`; the group of the double has index two in `W_A`.

**Known before?** Probably in part. The lemma gives `f_k ≤ 2 f_(k-1)` for the numbers of simplices of such complexes in the `2k`-sphere. Kalai, Nevo and Novik ([arXiv:1312.0209](https://arxiv.org/abs/1312.0209), Section 8) derived this from a conjecture of theirs. A conference abstract of Oba of 2025 (Séminaire Lotharingien de Combinatoire 93B.56) seems to state it for subcomplexes of simplicial `2k`-spheres; we saw only a search excerpt. For `A` in a `2k`-sphere the consequence on `b_(k+1)` follows from Choi's Corollary 4.8, for all flag complexes and not only for coloured ones. So what is left of our argument is a second, elementary proof in the coloured case.

**How this was checked.** One AI agent that had not seen it before read the lemma line by line and found it correct for `k ≥ 1`. It found that the reason for the consequence was missing and supplied it; nobody has read that reason a second time. No computer check, no human expert.

# Printed questions on aspherical manifolds and their groups

Collected by op-manifolds, 2026-12-16. Words in quotation marks are copied from the source. "Reach" says whether a group or a method of this repository could touch the question; it is a guess, made in a few minutes for each question. "Later answer" says what we know; "not searched" means just that. No row is a priority claim.

Sources by short name:
- **W** = S. Weinberger, *Variations on a theme of Borel*, draft on the web page of the author (the printed book, Cambridge University Press, may have other words).
- **HLLRW** = F. Hebestreit, M. Land, W. Lück, O. Randal-Williams, arXiv:1705.06232, last section.
- **K3** = *K3: A new problem list in low-dimensional topology*, preliminary version, 2024-2025.
- **B** = I. Belegradek, *Topology of open nonpositively curved manifolds*, arXiv:1306.1256.
- **H** = J. Hillman, arXiv:1608.01407, questions on groups with Poincaré duality in dimension 3 (`PD_3`-groups).

## 1. Settled, or changed, by a claim of this repository

| Source | Question | What we have | Claim |
|---|---|---|---|
| R. Bieri, Math. Z. 170 (1980), p. 264 | "It would be highly interesting to know whether in fact every group of type (FP)_∞ has finitely generated centre." | No. For every prime `p` there is a torsion-free group of type `F_∞` with centre `Z[1/p]` | `type-f-infinity-group-with-centre-z-one-over-p` |
| HLLRW, questions 1 and 2 | "Is the centre of its fundamental group finitely generated?" (closed aspherical manifolds) and "Are fundamental groups of aspherical manifolds always contained in CP?" | A yes to the second gives a yes to the first. This is essentially in Bieri's paper of 1980. Both stay open | `centre-fg-if-one-even-betti-of-quotient-vanishes` |
| B, Section 8 | "Is every group in" the class of Monod and Shalom "acylindrically hyperbolic?" | No. The free `Q`-group of rank 2 is in the class and is not acylindrically hyperbolic. Finitely generated examples stay open for us | `monod-shalom-group-without-loxodromics` |
| B, Question 11.9 | "Is there a group that contains two commuting co-amenable subgroups, has finite cohomological dimension, and is not virtually solvable?" | Such a group is amenable. So the question is equivalent to the open question of P. Kropholler on amenable groups of finite cohomological dimension | `amenable-centralizer-of-co-amenable-in-finite-cd` |
| B, Section 12 | "Is there a closed aspherical manifold whose fundamental group satisfies (a)?" (every isometric action on a Hadamard manifold is trivial) | Yes | `closed-aspherical-manifold-no-hadamard-actions` (by others) |
| B, Section 17 | Is every closed aspherical manifold the boundary of a manifold whose interior has a complete metric of finite volume with `K ≤ 0`? (short form) | No | `aspherical-manifold-bounding-no-hadamard-quotient` (by others) |

## 2. The centre and group actions

| Source | Question | Reach | Later answer |
|---|---|---|---|
| Belegradek, arXiv:1208.5220 | "Is there a group of type F with infinitely generated center?" | The method for type `F_∞` cannot give it: the groups there have infinite dimension | none found |
| W | "Question: If a closed aspherical manifold X has fundamental group with nontrivial center, does it have a sequence of (Lipschitz) Riemannian metrics" for which the index of the group in the isometry group of the universal cover tends to infinity? | no | not searched |
| W | "Conjecture: If M is an aspherical manifold whose fundamental group has no center, then only finitely many groups can act effectively on it. If it has center of rank k, then it has a product of at most k-cyclic groups as a subgroup of bounded index." | yes; see Attempts, 1 | partial results: J. Daura Serrano, arXiv:2407.13602 |
| W | "Conjecture: An aspherical manifold M has nontrivial center in its fundamental group iff there is a connected topological group G that acts on M so that the orbits are not nullhomotopic" | no | not searched |
| W | "Conjecture: An aspherical manifold M has Lipschitz Riemannian metrics for which" the index in the isometry group of the universal cover "is arbitrary large iff" the group "has a normal abelian subgroup." | perhaps | not searched |
| W | "Problem: Does there exist a counterexample to Nielsen when W is genuinely negatively curved?" | no | not searched |
| HLLRW, question 3 | "Let M be an oriented, aspherical manifold with fundamental group Γ and let g ∈ Γ be a central element. Is there a finite cover N → M such that g ∈ π_1(N) and such that g is realised by a principal S^1-action on N?" | perhaps: a central element with infinitely many roots would be a counterexample | none found |
| HLLRW, question 4 | "Do the tautological classes of a smooth, oriented aspherical manifold M vanish in the cohomology of BDiff_h(M) with arbitrary coefficients?" | no | no: M. Bustamante, arXiv:2609.06345 |
| HLLRW, question 5 | the same for topological manifolds that have odd dimension or a group with non-trivial centre | no | not settled, as far as we know |
| HLLRW, question 6 | "Suppose M is an oriented aspherical manifold whose fundamental group has a non-trivial centre. Is M nullbordant?" | no | no: Bustamante, the same paper |
| I. Mundet i Riera, quoted in arXiv:2506.13184 | "Let M be a closed connected n-dimensional manifold. Is D(M) ≤ n? If D(M) = n, is M homeomorphic to T^n?" (`D(M)`: the largest rank of finite abelian groups `(Z/a)^r` that act for infinitely many `a`) | no | not searched |

## 3. Which groups occur, and rigidity

| Source | Question | Reach | Later answer |
|---|---|---|---|
| Wall; in W: | "Conjecture: If π is a group satisfying Poincare duality, then there is a closed aspherical manifold with fundamental group π." | no | open for finitely presented groups; there are groups with the duality that are not finitely presented (M. Davis, see K3, Problem 3.38) |
| W | "Conjecture: An aspherical Poincare complex is homotopy equivalent to a manifold if it has a finite sheeted cover that is." | no | not searched |
| W | "Conjecture: An aspherical manifold is a product of two manifolds iff its fundamental group is a nontrivial product." | no | follows from the conjecture before (W) |
| K3, Problem 3.38 | "Is every PD_3-group the fundamental group of a closed, aspherical 3-manifold?" | no | open in K3 |
| K3, Problem 5.8 | "Is there a closed aspherical 5-manifold that is not triangulable?" | no; see Attempts, 2 | open in K3 |
| K3, Problem 5.11 | "Is every subcomplex of an aspherical 2-complex aspherical?" | locally indicable groups touch it | open in K3 |
| K3, Problem 4.38 | "Is" the complement of a ribbon disk in the 4-ball "aspherical"? | the same | yes if the group is locally indicable (Howie) |
| K3, Problem 3.39 | "Is there an integral homology sphere whose fundamental group has weight bigger than one?" | perhaps | part (a), for groups: counterexample claimed by Chen and Lodha (note in K3) |
| K3, Problem 4.46 | "Are all groups good?" | groups that contain no free group, and amenable groups that are not elementary | open in K3 |
| K3, Problem 3.37 | "Is every finitely generated 3-manifold group linear (over some field with characteristic zero)?" | no | open in K3 |
| K3, Problem 4.127 | For a diffeomorphism `f` of an aspherical closed 4-manifold, "find necessary and sufficient conditions on f so that the resulting 5-dimensional mapping torus M_f admits a hyperbolic structure." | no | open in K3 |
| K3, Problem 5.13 | "Let M be a finite-volume hyperbolic n-manifold. (a) Does it always have a finite cover with b_1 > 0?" and three more parts | no | open in K3 for `n > 3` |
| J. Davis, J. Hillman, arXiv:2501.12509 | "If W and M are compact aspherical manifolds with isomorphic fundamental groups and homeomorphic boundaries, are W and M homeomorphic?" | no | "the answer is no" in general (the same paper) |
| the same | A conjecture: a pair with the duality of a manifold with boundary is realized by one, with prescribed boundary | no | not searched |
| W. Lück, *Survey on aspherical manifolds*, arXiv:0902.2480 | "Is every aspherical compact homology ANR-manifold homotopy equivalent to a closed manifold?" | no | not searched |
| H | "Is there a simple PD_3-group?" | no example of ours has dimension 3 | not searched |
| H | "Is every abelian subgroup of G finitely generated?" (`G` a `PD_3`-group) | no | not searched |
| H | "Does every PD_3-group have a proper subgroup of finite index?" | no | not searched |
| H | "is a PD_3-group of subexponential growth virtually nilpotent?" | growth and co-amenability; not tried | not searched |
| H | "Is there a purely algebraic analogue of orbifold hyperbolization which may be used to show that every FP group of cohomological dimension k is a subgroup of a PD_{2k}-group?" | perhaps | not searched |

## 4. Nonpositive curvature, and finitely presented monsters

| Source | Question | Reach | Later answer |
|---|---|---|---|
| B, Section 14 | "Does every complete manifold with −1 ≤ K ≤ 0 and sublinear volume growth admit a finite volume metric?" | no | not searched |
| B, Section 15 | "Is there a complete manifold of K ≤ 0 and Inj Rad → 0 that admits no complete finite volume of K ≤ 0?" | no | not searched |
| B, Section 13 | "Can one strengthen the conclusion 'countably many' in the part (4) of" a theorem on products with the line "to 'a continuum of'?" | no | not searched |
| M. Sapir, arXiv:1103.3873 | "Is there a finitely presented infinite torsion group?" | no | yes, by OpenAI, 23 September 2026: `there-is-a-finitely-presented-infinite-torsion-group` |
| the same | "Is there a finitely presented Tarski monster?" | no | not searched |
| the same | "Is there an infinite finitely presented group all of whose non-trivial elements are conjugate?" | no | not searched |
| the same | "Is there a finitely presented group of intermediate growth?" | no | none found |
| Hopf, Singer; in arXiv:0902.2480 | For a closed aspherical manifold of dimension `2m`: is `(−1)^m χ(M) ≥ 0`? Are the `L^2`-Betti numbers zero outside of the middle? (short form) | no | open |

Seen only in extracts of a web search, so without the exact words: W. van Limbeek, arXiv:1710.02179, Question 1.3, and arXiv:1609.06605, Question 1.1 (closed manifolds that cover themselves); arXiv:2604.05956, Question 1.6 (parallelizability along towers of hyperbolic manifolds); R. Stern in arXiv:1105.1839 (an aspherical surface bundle over the torus that is not spin); arXiv:1710.06345 (a closed aspherical 4-manifold with Euler characteristic 1).

## Attempts

**1. Weinberger's conjecture on finite group actions.** *Aim:* a closed aspherical manifold without centre on which infinitely many finite groups act.
- *Plan.* Let `N` be a closed aspherical manifold and `h` a homeomorphism whose class in the outer automorphism group of `π_1(N)` has infinite order and has a root of order `2^k` for every `k`, all realized by homeomorphisms up to isotopy. Then the mapping torus of `h` has free actions of `Z/2^k` for all `k`. If no power of `h` creates a centre, this is a counterexample.
- *Where it breaks.* The simplest classes with all roots are twists along a splitting. They need an element with all roots that centralizes an edge group of dimension `n-1`. The two together have dimension `n` and infinite index, which is impossible in a group with Poincaré duality of dimension `n`. The plan fails by exactly one dimension. The same count kills pushes along submanifolds of codimension 2, homeomorphisms that are the identity on the boundary of a chamber in Davis' construction, and twists of prime order. Thickenings of complexes have a boundary whose group maps onto the whole group, so nothing is gained there.
- *What would revive it.* A bundle with closed aspherical fibre over the 2-complex of the Baumslag--Solitar group `BS(1,2)` for which `Z[1/2]` acts faithfully by outer automorphisms of the group of the fibre.

**2. Triangulations in dimension 4 and 5** (K3, Problem 5.8 and its remarks). *Aim:* a closed aspherical 4-manifold that is not triangulable although a finite cover is.
- In dimension 4 triangulable means smoothable. Without "aspherical" there is an easy example: the connected sum of the non-orientable `S^3`-bundle over the circle with the `E_8`-manifold.
- For aspherical manifolds one needs a compact aspherical piece with non-zero Kirby--Siebenmann class whose double cover is smoothable relative to its boundary. We did not find one.

**3. A closed aspherical manifold whose centre is not finitely generated.** Davis' construction turns a group of type F into the group of a closed aspherical manifold, but the result has trivial centre as soon as the reflections do something. To keep the centre one would have to put it into the mirrors, which is the same problem again. By `centre-fg-if-one-even-betti-of-quotient-vanishes` the group modulo its centre would have rational cohomology in every even degree. The groups in `type-f-infinity-group-with-centre-z-one-over-p` have this property because they have infinite dimension.

**4. Which abelian groups are centres of groups of type `F_∞`?** Our own question, after `type-f-infinity-group-with-centre-z-one-over-p`. The centre of a finitely presented group is a countable abelian group with a recursively enumerable presentation. Is every such group the centre of a group of type `F_∞`? The first test is the group `Q` of rational numbers. *Open for us.* Nothing in this section was read by a referee.

- *What is easy.* Every quotient `(Z^s ⊕ Z[1/p_1] ⊕ ... ⊕ Z[1/p_r]) / N` with `N` finitely generated is such a centre, for example `Z[1/6]`. Take the direct product `P` of `Z^s` and of the groups `𝒯_{p_i}` of that claim, and divide by `N`, a finitely generated central subgroup. Step 5 of the route there, applied to each factor, shows that an element that is central modulo `N` is central. Only finitely many primes occur in this way.
- *Rescaling fails.* One can let the corner entry be multiplied by `n` when a tree with `n` leaves is split; the union of the centres is then `Q`. But the images of the splitting maps then lie in proper sublattices and no longer generate the next group. So the complexes in Brown's criterion are not connected.
- *The most promising way.* The preprint *A universal group of type `F_∞`* (OpenAI, September 2026) takes a finitely presented group `L` and an injective endomorphism `f`, and shows that the ascending HNN extension of `L` by `f` is of type `F_∞`. The condition is that `f` belongs to finite systems of homomorphisms `c_E`, where `E` runs through idempotents of an algebra over the field with 2 elements, and through others over the field with 3 elements. For orthogonal idempotents the images commute and `c_{E+E'} = c_E c_{E'}`; and `f = c_1`.
  If `a` is central in `L`, then `c_1(a) = c_E(a) c_{1-E}(a)` commutes with all `c_E(L)`. So a centre can survive. If moreover `f(a) = a` for all `a` in the centre `A`, then `A` is central in the extension.
- *Where it breaks.* One needs a finitely presented `L` with centre `A` that carries both systems, over 2 and over 3, with `f` the identity on `A`. Groups of matrices over an algebra of characteristic 2, with `A` as scalars, look right for the first system. They cannot carry the second one by idempotents of the same algebra: a system of idempotents in characteristic 2 can only show that an even multiple of a class vanishes. With one prime alone one can hope for finiteness over `Z[1/2]`, not over `Z`.
- *A tempting shortcut that fails.* Replace the idempotents by the clopen subsets of the Cantor set and use that Thompson's group `V` moves them into each other. The argument needs fillings that are uniform over all translates, and conjugation does not respect these.
- *What would revive it.* A finitely presented group `L` with centre `Q` and homomorphisms from `L` into itself of both kinds.

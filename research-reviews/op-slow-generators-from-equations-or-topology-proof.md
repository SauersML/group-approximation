VERDICT: correct
REVIEWER: slow-ref-1
PROVER: op-fluids

Checksums (sha256) of the third version, which this review is about:

- claim `op-slow-generators-from-equations-or-topology.md`: 0f532d3db09ef4770b1920407421d3b8e731569b398caeb7eb4460196188278a
- proof `op-slow-generators-from-equations-or-topology-proof.md`: 1020aa72d459a9f58c040634e61bf9707df9b2d9999dfaecf4117be732a2dd7a (the same file as in the second round)
- page of the question `op-countable-groups-have-slow-generating-sets.md` (remarks at the end): 2c7a38049c75ee73569b1587aad36e5d752f1ef5d41e5f876f1cb3d20a1ba7c4

All three parts and their proofs are correct. I verified every step myself. In the second and third round I compared all three files with their earlier versions and checked every changed sentence and quotation. They are correct, and all corrections that I required are settled.

## The proof, step by step

**Reduction.** If `G` is finitely generated, the other claim (which I reviewed separately and found correct) gives an infinite slow generating set. Otherwise every generating set is infinite. Correct. The header now declares this dependency.

**Lemma.** Let `N^r` be the union of `S(w_1), …, S(w_n)`; the aim is that one of them is `N^r`. For fixed `b ∈ N^{r−1}` the element `w_i(y, b)` lies in `G * ⟨y⟩` because `b` has entries in `N ≤ G`, so the sets `{a : w_i(a, b) = 1}` are solution sets in one variable, and one of them is `N` by hypothesis. Hence `N^{r−1}` is the union of the `D_i`. If some `D_i` is everything, `S(w_i) = N^r`. If none is, for every `i` there is a pair `(a_i, b_i)` with `w_i(a_i, b_i) ≠ 1`; then `{b : w_i(a_i, b) = 1}` is a solution set with coefficients in `G`, misses `b_i`, and contains `D_i`. This contradicts the induction hypothesis. Correct. It is important that equations have coefficients in `G` and not only in `N`, and the text has this.

Border cases: a finite `N ≠ 1` never satisfies the hypothesis (it is a union of points `y = a`); `N = 1` satisfies it, and then `G` is finitely generated and covered by the reduction.

**Step 2.**

- `y_M = (y_1 … y_{M−1})^{-1}h` lies in `N` since `h ∈ N`. For `k = 0` the tuple is empty and `y_1 = h`. There is no condition for `k = 0`. Correct.
- For `k ≥ 1` the Lemma is used with `r = M − 1 = k ≥ 1`. After elimination of `y_M`, `W g_j^{-1}` has coefficients in `F ∪ {h, g_j} ⊆ G`. There are finitely many pairs `(W, j)`. Correct.
- Count of letters: `W` has at most `j ≤ k = M − 1` letters, so it misses some index `l` among `M`. The word is taken before the elimination of `y_M`, which is what is needed.
- The special point. For `l < M`: `y_l = h`, the others 1, and the formula gives `y_M = h^{-1}h = 1`. For `l = M`: all free variables are 1 and `y_M = h`. In both cases this is a point of `N^{M−1}`, and all letters `y_i` of `W` with `i ≠ l` have the value 1. So the value of `W` is a product of at most `j` elements of `F ∪ F^{-1}`, which is not `g_j` because `g_j ∉ F_k^{(j)}` for `j ≤ k`. So `S_{W,j}` is proper. Correct. (I also ran this substitution on 20000 random words over the symmetric group of degree 5, for `k ≤ 5`: no failure.)
- `h_{k+1} = y_1 … y_M ∈ ⟨F_{k+1}⟩`; `F_{k+1}^{(k+1)}` is finite and `G` is infinite, so `g_{k+1}` exists. Repeated `h_k`, and `h_k` that already lie in `⟨F_k⟩`, do no harm.
- `X` contains `E` and generates all `h_k`, so it generates `G`; `g_j ∈ X^{(j)}` would give `g_j ∈ F_k^{(j)}` for some `k ≥ j`. So `X` is slow. Correct.

**Part 2, linear groups.** One may enlarge the field to an algebraically closed one. The closure `A` of `G` is an algebraic group, `A°` is irreducible, open and of finite index, and `N = G ∩ A°` has finite index in `G`. A nonempty open subset of `A°` is open in `A` and meets `G`, so `N` is dense in `A°`; a dense subset of an irreducible space is irreducible. Solution sets are closed for the Zariski topology. So `N` satisfies the hypothesis. Correct in all characteristics.

The passage to `N` is necessary. The infinite dihedral group is linear, and it is the union of the proper solution sets of `[y, r] = 1` (rotations; `r` a rotation of infinite order) and `y^2 = 1` (reflections and 1). The page of the question now says this correctly.

**Part 2, mixed-identity-free groups.** `w ≠ 1` has a proper solution set by definition, and a proper solution set forces `w ≠ 1`. The commutator `[w_1, uw_2u^{-1}]` has the value 1 wherever `w_1` or `w_2` has. If it is 1 for all `u`, then `w_1` centralizes the normal closure of `w_2`.

The centralizer statement now has a proof in the text. I checked each half-sentence, for a free product `P` of two nontrivial groups, a normal subgroup `R ≠ 1`, and `c ≠ 1` that commutes with `R`:

- *`R` contains a translation `t` along an axis.* If `r ∈ R`, `r ≠ 1`, fixes a vertex of the Bass–Serre tree, the vertex is unique, because edge stabilizers are trivial. Some conjugate of `r` fixes only another vertex, and a product of two elements with disjoint nonempty fixed sets is a translation. Correct. The text states this without the reason; one half-sentence could be added.
- *`c` is a translation along the same axis.* `c` preserves the axis of `t` and does not reverse it, since it commutes with `t`. If it fixed a vertex of the axis, it would fix the axis pointwise and be 1. Correct.
- *The centralizer of `c` is infinite cyclic.* It acts on the axis of `c` by translations, and faithfully, because edge stabilizers are trivial. Correct.
- *All conjugates of `t` have the same axis.* They lie in `R`, so they commute with `c`, so their axis is that of `c`. Correct.
- *Then both factors have order 2.* The axis of `gtg^{-1}` is the image under `g` of the axis of `t`, so `P` preserves the axis. A factor fixes a vertex of the tree, hence also the nearest point of the axis, so it acts on the axis through a group of order at most 2, and faithfully. Correct.

Here the factor `⟨y⟩` is infinite, so this case is excluded.

**Part 3.** `X ∪ {1}` is a finite set together with a sequence and its limit, so it is compact, and so is `Y`. If `X` is fast, `G` is a continuous image of `Y^j`, so compact. A countable compact Hausdorff space that is not empty has an isolated point by Baire, a group with an isolated point is discrete, and a compact discrete space is finite. Correct. `X` is infinite because `G` is assumed not to be finitely generated at this place.

**The new remark after part 3 (Fujita and Shakhmatov).** The quoted statement is true for countable groups, and it has a short proof that does not need the paper. Let `G = {g_1, g_2, …}` be a countable group with a metrizable group topology, and let `U_1 ⊇ U_2 ⊇ …` be a base of open neighbourhoods of 1.

- If `G` is generated by a sequence `s_n → 1` and `H` is an open subgroup, then `H` contains almost all `s_n`, so `G` is generated by `H` and finitely many `s_n`.
- Conversely, suppose that for every open subgroup `H` the group `G` is generated by `H` and a finite set. The subgroups `⟨U_n⟩` are open. Choose a finite `F_1` with `G = ⟨F_1 ∪ U_1⟩`. Let finite sets `F_1, …, F_n` with `G = ⟨F_1 ∪ … ∪ F_n ∪ U_n⟩` be given. There is a finite `F` with `G = ⟨F ∪ U_{n+1}⟩`. The elements of `F` and `g_n` are products of elements of `F_1 ∪ … ∪ F_n ∪ U_n` and their inverses. So there is a finite `F_{n+1} ⊆ U_n` such that `⟨F_1 ∪ … ∪ F_{n+1}⟩` contains `F` and `g_n`; then also `G = ⟨F_1 ∪ … ∪ F_{n+1} ∪ U_{n+1}⟩`. The union of all `F_n` generates `G`, and only finitely many of its elements lie outside a given `U_m`. Written as a sequence (filled up with 1 if it is finite) it converges to 1. ∎

So the conclusion for part 3 is right: part 3 applies to every countable infinite group with a metrizable group topology such that for every open subgroup `H` the group is generated by `H` and a finite set, in particular if there is no proper open subgroup. This contains Khelif's theorem on subgroups of compact groups, where open subgroups have finite index and the topology may be taken metrizable.

**Attempts to break the statement.** Groups that violate the hypothesis of part 1 exist, and I found no contradiction with the conclusion:

- Infinite dihedral group with `N = G`: covered by two proper solution sets; it is finitely generated.
- A countable infinite extraspecial `p`-group: for noncentral `a` it is the union of the `p` proper sets `[y, a] = z`, `z` in the centre `Z`. The same happens for every `N` that generates it together with a finite set. Then `NZ` has finite index. If `N` were abelian, the image of `N` modulo `Z` would be a subspace of finite codimension on which the nondegenerate commutator form vanishes, so it would lie in its own annihilator, which has finite dimension, and the group would be finite. So some `a ∈ N` is not central in `N`, and the sets `{y ∈ N : [y, a] = z}` are proper and cover `N`. The finite subsets of the group need more and more generators. So neither part 1 nor the other claim applies directly. The quotient by `Z` is infinite abelian, so the group does have an infinite slow generating set.
- Even permutations with finite support satisfy a mixed identity; they are covered by the other claim.
- Direct sums of finite groups, Pruefer groups, finite-by-abelian groups: no conflict.

## Required corrections

None, neither for the claim and its proof nor for the page of the question.

## Optional remarks

- Claim, "Priority": a comma is missing between "arXiv:math/0411466" and "arXiv:2206.10712".
- Claim, part 3: the finite set `E` is not needed, because finitely many terms may be put in front of a sequence that converges to 1.

## Quotations

Checked against the text copies.

- arXiv:1510.01689, Theorem 2.10: the end of the proof is as described (a compact symmetric generating set from a sequence that converges to 1, then Baire). Correct.
- arXiv:1811.12154, Theorem 1(ii): `GL_n(K)`, `n ≥ 1`, and `SL_n(K)`, `n ≥ 2`, infinite `K`. Correct. The paper does not treat arbitrary subgroups of `GL_n(K)` and does not mention mixed identities.
- Khelif's note, C. R. Acad. Sci. Paris 342 (2006) 377–380: the reference is right.
- arXiv:2206.10712 (A. Jarnevic, D. Osin, K. Oyakawa; J. Algebra 635 (2023) 348–372), Corollary 1.6: "Every countable MIF group has an unbounded Cayley graph." The credit in the claim is right. Their definition of MIF (Definition 1.4) is the one used here. The method is different, as the claim says (Baire category in the space of length functions). Their Theorem 1.5 gives a generating set whose Cayley graph is the Moss graph; this graph contains an isometric copy of every finite connected graph, so its vertices have infinite degree and the generating set is infinite. So the known result is the full statement for mixed-identity-free groups, also for finitely generated ones.
- Fujita and Shakhmatov, Proc. Amer. Math. Soc. 131 (2003) 953–961: I know the abstract through a search engine only. The statement in the claim is true by the proof above.

## The page of the question

What I checked and found true:

- The squares are fast (four squares) and the powers of 2 are slow in the integers.
- Kourovka 18.83 is quoted word for word from arXiv:1401.0300v52 of 14 December 2026, and there is no comment. The quotations from arXiv:1510.01689 and arXiv:1811.12154 are word for word, and "Bergman property" in the second means that every generating set is fast.
- The new quotations are word for word: Bergman's Question 8 in arXiv:math/0401304, with (4) as described; Kourovka 16.88, which has no answer in v52; and the sentence after Corollary 1.6 in arXiv:2206.10712. All six questions are the same, by the reason given.
- Bergman's text after Question 8 says that no abelian group that is not finitely generated has property (4). The two new items of "What is known" are correct.
- Khelif's results are Théorème 9, Théorème 10, Corollaire 11 and Théorème 13; proofs of the second and third are in arXiv:1510.01689 (2.10, 2.11), and the others are announced in the note. Cornulier's Remark 2.5 says what is stated, for the reason stated.
- "What is known", item on equations: now correct. It asks for a suitable `N` and no longer says that linear groups themselves are not covered.
- Preimages of slow generating sets are slow generating sets: the preimage generates a subgroup that contains the kernel, and lengths do not grow in the quotient. Points 1, 2 and 4 for a counterexample follow.
- Point 3, new second sentence: it follows from part 3 and the statement on open subgroups that I prove above. Correct. For the discrete topology and `H = {1}` it says again that `G` is not finitely generated.
- Markov's theorem is stated correctly for countable groups, and finitely generated groups are no counterexamples by point 1.
- The extraspecial `p`-group: correct. That an `N` as in point 2 is never abelian is proved above; the element `a` is then taken in `N` and outside the centre of `N`.
- Attempt 2, bounded exponent: correct. For `h` of infinite order: if `b ≠ 0`, then `|ap + bq| ≥ q − Np > N`; if `b = 0` and `a ≠ 0`, then `|ap| ≥ p > N`; so `g = 1`. For `h` of order `m` and `a` prime to `m`, `h^a` generates `⟨h⟩`, so `g = h^{at}` with `|t| ≤ N`, and `t ≠ 0` because `g ≠ 1`. Modulo `m`, `t` is `i` times the inverse of `a`, and for varying `a` this runs through all residues that have the same greatest common divisor with `m` as `i`; there are `φ(o)` of them. Each has a representative among the `2N` numbers `±1, …, ±N`. So `φ(o) ≤ 2N`, which bounds `o` in terms of `N` only. (A computation for `m < 400` and `N = 1, 2, 3, 5` gives the largest orders 6, 6, 10, 14.)
- Attempt 1, "Where it breaks": now correct.

Not checked: everything that rests on `op-locally-finite-simple-groups-have-slow-generators`, that is, "locally finite simple groups" in the first paragraph, the last item of "What is known", point 5, and the last item of Attempt 1. I did not read that claim.

Required corrections: none.

Optional:

- First paragraph, "Settled for: …" reads like a complete list, but Khelif's cases (subgroups of compact groups, solvable-by-finite groups) are missing. Add them, or write "Settled for, among others".
- "What is known", item on equations: "the result just named" stands five items after the result. Better: "the result of arXiv:2206.10712".
- "What is known": Khelif also announces the result for infinite ω-stable groups of finite Morley rank (Corollaire 12).

## Sources and earlier work

Searched on 2026-12-16.

- Web searches with the words: Cayley bounded, Bergman property, countable group; infinite width, unbounded Cayley graph, slow generating set, Poizat; mixed identities and Cayley graphs of infinite diameter; generic length functions, Zariski topology, equations that cover a group; countable linear groups, Zariski dense, strong uncountable cofinality; finite width, Tolstykh, Bergman, locally finite; Khelif, "générateurs lents", groupe dénombrable; Kourovka 18.83 and 16.88; compactly generated metric groups and sequences converging to the identity; cobounded actions with unbounded orbits.
- arXiv metadata for "Cayley bounded" (no entry), "Bergman property" in math.GR (11 entries, none on this), and "Cayley graph" with unbounded and countable (no entry).
- Papers that cite arXiv:2206.10712, arXiv:1811.12154, arXiv:1510.01689 and Khelif's note, titles only, from one citation database.
- Read: arXiv:1811.12154 and Khelif's note in full; the relevant parts of arXiv:1510.01689, arXiv:math/0411466, arXiv:2206.10712, arXiv:math/0401304 and the Kourovka Notebook v52.

Result. Mixed-identity-free groups: known, arXiv:2206.10712, Corollary 1.6. `GL_n(K)`, `SL_n(K)`: known, arXiv:1811.12154. For part 1 and for arbitrary countable linear groups I found no earlier statement. I found no answer to the general question. MathSciNet and zbMATH were not checked, and citation lists are incomplete.

# Who is heard? A table, and what the product of two free groups would decide

All groups on this page can be *counted* by finite permutations: they are residually finite. Which of them can also be *heard exactly*, so that all norms are right in the limit? The definitions, and the obstruction that is called "the swap" here, are on the page [Counted, but not heard](heard-exactly.md). `F` is the free group with two generators.

**Two ways to hear.** *By permutations:* finite sets, without the constant functions (also called PPermF or PPF). *By unitaries:* homomorphisms to groups of unitary matrices of finite size (PMatF or PMF). If the images are finite groups, one says PFF. Permutations are the strongest demand: PPF gives PFF, and PFF gives PMF. All three pass to subgroups. PMF and PFF pass to larger groups in which the first one has finite index. For permutations this is not known.

## The table

"Open" means: we found no answer. If somebody has asked the question in print, this is said.

| Group | by permutations | by unitaries | Why |
|---|---|---|---|
| residually finite amenable groups (countable) | yes | yes | Magee's survey, Section 2.1 |
| free groups | yes | yes | Bordenave and Collins; for unitaries first Haagerup and Thorbjørnsen |
| limit groups, among them the groups of closed orientable surfaces with at least two handles | yes | yes | Louder and Magee; for surfaces Magee, Puder and van Handel show that random permutations do it |
| `F x K` with `K` finite; `F x Z`; more generally `G` extended by `F` (semidirect product), where `G` is amenable, residually finite and finitely generated; `Z/2 wr F` | **yes** | yes | the section "With finite company" below; for unitaries Gao, Kunnawalkam Elayavalli and Mj, Theorems 1.1 and 1.2 |
| free products of finitely many finite groups, such as `PSL_2(Z)`; free products of finitely many copies of `Z` and `Z/2` | yes | yes | Barbieri and Jezernik, Theorem 1.1 (random permutations); Bordenave and Collins, who also allow random matchings |
| `SL_2(Z)`; the braid group on 3 strands; `PSL_2(Z) x K` with `K` finite; `Z^2` extended by `SL_2(Z)`; `Z/2 wr PSL_2(Z)` | **yes** | yes | the section "The modular group" below |
| other groups with a free subgroup of finite index, such as `GL_2(Z)` | open in general | yes | the step to larger groups of finite index is known for unitaries only |
| right-angled Artin groups, groups of closed hyperbolic 3-manifolds, all virtually special groups | some yes, some no; for closed hyperbolic manifolds of dimension at least 3 not known in any case | yes | Magee and Thomas; Gao, Kunnawalkam Elayavalli, Manzoor and Patchell (finite images); van Handel's survey, Section 4.2.1 |
| `F x F` | **open**; Magee asks about one candidate (Question 2.8) | yes | see the next section |
| `F x F x F`; `G x H x K` with `G`, `H` not amenable, `K` not abelian, all three residually finite | no | yes for `F x F x F` | Magee, Proposition 2.7; Gao and others |
| `F wr Z/2` (two copies of `F` and a swap) | **no** | yes | the swap; it contains `F x F` with index 2 |
| free groups of finite rank extended by `Z` | yes for `F x Z`; open in general | yes in some cases; open in general (for finite images asked by Gao, Kunnawalkam Elayavalli and Mj) | their Theorems 1.3 and 1.4 |
| braid groups on 4 and 5 strands, pure braid group on 4 strands | open | open; for the pure braid group on 4 strands and finite images asked by Gao, Kunnawalkam Elayavalli and Mj | they contain the pure braid group on 4 strands |
| braid groups on at least 6 strands | **no** | open | the swap |
| pure braid groups on 5 and 6 strands | open | open | contain `F x F`; we see no swap, since pure braids do not permute the strands |
| pure braid groups on at least 7 strands | no | open | contain `F x F x F` |
| mapping class groups, punctures may be permuted: at least two handles; one handle and at least 4 punctures; no handle and at least 6 punctures | **no** | open | the swap, see below |
| mapping class groups of the sphere with 5 punctures and of the torus with 2 or 3 punctures | open | open | we see no swap there |
| `Out(F_n)` and `Aut(F_n)`, `n >= 3` | **no** | open | the swap |
| `Aut(F_2)` | open | open | the braid group on 4 strands modulo its center has index 2 in it |
| `SL_3(Z)` | not discussed here | open, asked by Magee and de la Salle | |
| `SL_n(Z)`, `n >= 4` | no | no | Magee and de la Salle. For permutations alone the swap is enough: two blocks `SL_2(Z)` on the diagonal, exchanged by a permutation matrix |

**Mapping class groups.** One needs two disjoint pieces of the surface and a map of the surface that carries the first piece to the second. With two handles the pieces are two handles. On the sphere with at least 6 punctures they are two discs with three punctures each. On the torus with at least 4 punctures they are two rings with two punctures each. In each piece there are two curves that meet and cannot be separated. For the handle, the twists along two curves that meet once generate a group that maps onto `SL_2(Z)`. In the other two cases the curves meet twice, and the twists generate a free group. Maps of disjoint pieces commute. The map that carries one piece to the other must preserve the orientation. With more punctures or handles it still exists, because the complements of the two pieces are of the same type. So the theorem applies.

## With finite company

**Theorem.** Let `F` be a free group of finite rank at least 2.
1. For each finite group `K` the product `F x K` is heard exactly by finite permutations.
2. Let `F` act by automorphisms on a finitely generated group `G` that is amenable and residually finite. Then the semidirect product of `G` with `F` is heard exactly by finite permutations. For example `F x Z`, and `Z^2` extended by a free group of matrices.
3. For each finite abelian group `A` the wreath product `A wr F` is heard exactly by finite permutations.

*Proof of 1.* Let `K` have `k` elements. It acts on itself, so it is a subgroup of the group `S_k` of all permutations of `k` places. Let `X` be the set of all lists of `k` different numbers from 1 to `N`. The group `S_N` acts on the entries of the lists and `K` on the places. The two actions commute, and `K` acts *freely*: only 1 fixes a list. We send the letters of `F` to random elements of `S_N`.

Look at `l^2_0(X)` as a representation of `S_N`. As `S_N` is transitive on `X`, the trivial representation does not occur. Only those irreducible representations occur whose diagram has at most `k` boxes below the first row. For large `N` their number does not depend on `N`, their dimensions are at least 2 and at most `N^k`. By a theorem of E. Cassidy, for each of these types the letters of `F` converge strongly in probability. There are finitely many types, so for each `N` we can choose the elements of `S_N` such that this holds for all types at once. It then also holds for polynomials whose coefficients are matrices of a fixed size (Magee's survey, Proposition 3.3).

Now split `l^2_0(X)` under `K`: it is the sum of spaces `E_V ⊗ V`, where `V` runs through the irreducible representations of `K`, `K` acts on `V` and `S_N` on `E_V`. Each `E_V` is a sum of the types above. It is not 0 for large `N`: as `K` acts freely, `l^2(X)` consists of `|X|/k` copies of `l^2(K)`, and only one copy of the trivial representation was taken away. Let `z` be the sum of all `z(g, h) (g, h)` with `g` in `F` and `h` in `K`. On `E_V ⊗ V` it acts as a polynomial in the letters of `F` with coefficients `z(g, h) V(h)`. So its norm there tends to the norm of the sum of all `z(g, h) λ(g) ⊗ V(h)`. The largest of these numbers over all `V` is the norm of `z` on `l^2(F x K)`, since `l^2(K)` is the sum of all `V`, each at least once. QED

*Proof of 2 and 3.* Gao, Kunnawalkam Elayavalli and Mj (arXiv:2607.29571, proofs of Theorems 1.1 and 1.2) show, for `F` and any other exact group in its place (in case 3 also residually finite): there are homomorphisms from the semidirect product `Γ` to groups `K_n x F` with `K_n` finite, such that for each `z` in the group ring of `Γ` the norm of the image of `z` on `l^2(K_n x F)` tends to the norm of `z` on `l^2(Γ)`. In case 2 `K_n` is a finite quotient of `G` together with its automorphisms. In case 3 it is a finite power of `A` together with permutations of the factors. By 1 the groups `K_n x F` are heard exactly by finite permutations. Choose for each `n` a finite set for `K_n x F` that is good enough for the first `n` elements of a list that is dense in the group ring. QED

The same as graph pages: [claim](../research/free-times-finite-has-strong-permutation-models.md) and [proof](../research/free-times-finite-has-strong-permutation-models-proof.md). We found no earlier statement of this theorem (two short searches on 16 December 2026). It is a short consequence of the two results that it quotes. The idea to use lists for part 1 is due to the AI reader of this page.

## The modular group

Let `M = PSL_2(Z)`. It is generated by an element `x` of order 2 and an element `y` of order 3, and there are no other relations.

**Theorem.** Let `Γ` be a group with a normal subgroup `N` such that `Γ/N` is isomorphic to `M`. If `N` is finitely generated, amenable and residually finite, then `Γ` is heard exactly by finite permutations.

**Examples.**

- `SL_2(Z)`. Here `N` consists of 1 and -1.
- `M x K` for each finite group `K`.
- The braid group on 3 strands. Here `N` is the center, a copy of `Z`.
- `Z^2` extended by `SL_2(Z)`. Here `N` is `Z^2` extended by 1 and -1.

**What is the difficulty?** `M` contains free groups `H` of finite index, and these are heard. One can build an action of `M` from an action of `H`, but then the functions on the finite set `M/H` stay inside, with their own tones. For a fixed `H` these are wrong. So one needs free groups `H` for which the tones of `M/H` itself are nearly right. Such `H` exist by a theorem of Y. Shen and Y. Wu.

**Lemma (building on a good set).** Let `H` be a subgroup of finite index in a countable group `Γ`, and let `H` be heard exactly by finite permutations. Then there are finite sets `X_1, X_2, ...` with an action of `Γ` such that for each `z` in the group ring of `Γ` the norm of `z` on `l^2_0(X_j)` tends to the larger one of two numbers: the norm of `z` on `l^2_0(Γ/H)`, and the norm of `z` on `l^2(Γ)`.

*Proof.* Let `W_j` be finite sets on which `H` is heard. Choose `r_1, ..., r_m` in `Γ`, one from each class `rH`. Let `X_j` be the set of all pairs `(r_a, w)` with `w` in `W_j`. An element `g` of `Γ` acts like this: write `g r_a = r_b h` with `h` in `H`, and send `(r_a, w)` to `(r_b, hw)`. This is an action, and the first entries move as in `Γ/H`. So `X_j` lies over `Γ/H`, with one copy of `W_j` over each point.

A function on `X_j` with sum 0 is in one way the sum of a function that depends only on the first entry, with sum 0, and a function that has sum 0 over each point of `Γ/H`. The two kinds are perpendicular to each other, and `Γ` keeps both. On the first kind `z` has the same norm as on `l^2_0(Γ/H)`.

On the second kind `z` acts as an `m x m` matrix whose entries are elements of the group ring of `H`, acting on `l^2_0(W_j)`. The matrix does not depend on `j`: its entry at `(b, a)` is the sum of all `z(g) h` with `g = r_b h r_a^(-1)`, `h` in `H`. As `H` is heard, also with matrices of a fixed size (Magee's survey, Proposition 3.3), the norm tends to the norm of the same matrix on `m` copies of `l^2(H)`. This is `l^2(Γ)` with the action of `z`. QED

*Proof of the theorem.*

*Step 1: good sets without fixed points.* Let `x` and `y` act on `6n` points by random permutations of order 2 and 3 *without fixed points*. Shen and Wu (arXiv:2511.02517, Theorem 4.8) show for each `z = z*` in the group ring of `M` and each `eps > 0`: with probability tending to 1 the norm of `z` on the functions with sum 0 is at most `1 + eps` times its norm on `l^2(M)`. Use this for `z*z` instead of `z`; then it holds for all `z`. So there are sets `Y_1, Y_2, ...`, on which `x` and `y` have no fixed points, such that for each `z` the norm on `l^2_0(Y_n)` is in the limit at most the norm on `l^2(M)`. (Choose `Y_n` good enough for the first `n` elements of a list that is dense in the group ring of `M`.)

*Step 2: the stabilizers are free.* `M` is not amenable. So by Kesten's theorem the average of `1, x, y, y^(-1)` has norm less than 1 on `l^2(M)`. If `M` had more than one orbit on `Y_n`, this average would have norm 1 on `l^2_0(Y_n)`. So for large `n` there is one orbit, and `Y_n = M/H_n`, where `H_n` consists of all elements that fix one chosen point. By Kurosh's theorem a subgroup of `M` is a free product of a free group and of groups that are conjugate to subgroups of the groups generated by `x` and `y`. If `H_n` were not free, it would contain a conjugate of `x`, `y` or `y^(-1)`, and then `x`, `y` or `y^(-1)` would have a fixed point, which is excluded. So `H_n` is free. It has finite index in `M`, so it has finite rank, and the rank is at least 2, since `M` is not amenable.

*Step 3: over a free group everything splits.* Let `Γ_n` be the set of all elements of `Γ` that lie over `H_n`. It has finite index in `Γ`. As `H_n` is free, `Γ_n` is a semidirect product of `N` with `H_n`. By part 2 of the theorem in the section "With finite company" `Γ_n` is heard exactly by finite permutations.

*Step 4: the end.* Use the lemma for `Γ_n` in `Γ`. We have to look at `Γ/Γ_n = M/H_n = Y_n`. Let `z` be in the group ring of `Γ` and `z'` its image in the group ring of `M`. By Step 1 the norm of `z` on `l^2_0(Y_n)` is in the limit at most the norm of `z'` on `l^2(M)`. As `N` is amenable, this is at most the norm of `z` on `l^2(Γ)`. So the larger one of the two numbers in the lemma tends to the norm of `z` on `l^2(Γ)`. Choose for each `n` one of the sets of the lemma that is good enough for the first `n` elements of a list that is dense in the group ring of `Γ`. QED

**More groups.**

1. *Another quotient.* The group `M` can be replaced by each finitely generated subgroup `Λ` of `M` that is not amenable: one looks at the same sets `Y_n` and lets only `Λ` act. These groups `Λ` are the free products of finitely many copies of `Z`, `Z/2` and `Z/3` that are not amenable.
2. *Lamps.* Let `A` be a finite abelian group. Then `A wr M` is heard exactly by finite permutations. Here `N` is a sum of copies of `A`, one for each element of `M`, and is not finitely generated. But the part over `H_n` is `A^m wr H_n`, where `m` is the index of `H_n` in `M`. So part 3 of the theorem in the section "With finite company" can be used in Step 3.

**Not covered.** For free products with other finite factors the random actions of Barbieri and Jezernik have the right tones, but elements of finite order usually have fixed points there, so the groups `H_n` are not free. This proof would need the same theorem without fixed points. For groups like `GL_2(Z)`, where finite groups are glued along a common subgroup that is not normal, we found no random actions with the right tones at all.

The same as graph pages: [claim](../research/amenable-by-modular-has-strong-permutation-models.md) and [proof](../research/amenable-by-modular-has-strong-permutation-models-proof.md). We found no earlier statement (two short searches on 16 December 2026).

## What `F x F` would decide

**The question in exact form.** Suppose that finite permutations hear `F x F` exactly. As `F x F` is given by finitely many relations, we may take homomorphisms. For large `n`, by Lemma 3 of [the main page](heard-exactly.md) there is only one possible shape: a finite group `Q_n`, on which the first factor acts by multiplication from the left, through a homomorphism `α_n` from `F` onto `Q_n`, and the second factor from the right, through another one, `β_n`. So the question is whether such `Q_n`, `α_n`, `β_n` exist with all norms right in the limit. Three things are necessary:

1. *Every nonamenable subgroup must fill `Q_n`.* If `L` is a nonamenable subgroup of `F` with finitely many generators, then `α_n(L) = Q_n` for all large `n` (Lemma 2). In particular `Q_n` is equal to its commutator group: take `L` inside the commutator group of `F`.
2. *`Q_n` has no small representations.* For each `d` and all large `n`, each homomorphism from `Q_n` to the unitary `d x d` matrices is trivial. *Proof.* By a theorem of Jordan a finite group of unitary `d x d` matrices has an abelian subgroup of index at most `J`, where `J` depends only on `d`. Let `L` be the intersection of all subgroups of `F` with index at most `J`. It has finite index, so it has finitely many generators and is not amenable. It is mapped to an abelian group. But `α_n(L) = Q_n` for large `n`. So the image of `Q_n` is abelian, and by 1 it is trivial. QED
3. *`α_n` and `β_n` are not related.* For all large `n` no automorphism `θ` of `Q_n` satisfies `β_n = θ α_n`. *Proof.* Otherwise the pairs `(g, g)` act by `q -> α_n(g) q θ(α_n(g))^(-1)`. They form a nonamenable group, so they reach every point. As in the proof of Theorem 2, `θ` fixes only 1, and by Rowley's theorem and 1 `Q_n` is trivial. QED

Magee's candidate is `Q_n = S_n`, all permutations of `n` things, with random `α_n`, `β_n`. In this exact form it cannot work, for a simple reason: the sign of a permutation is a nontrivial representation of `S_n` with `d = 1`. This contradicts 2. The function "sign" on `S_n` has sum 0, and it is fixed by all words in which each letter, together with its inverse, occurs an even number of times. These words form a nonamenable group. So the alternating groups `A_n` should be taken instead. For them we see no obstacle.

**If the answer is yes.** Then there are finite groups with two generators for which all norms are right in the limit when they act on themselves by multiplication. For the sum of the generators alone such groups are known (Ramanujan graphs). For all norms at once we know of no example; for `S_n` with random generators Magee calls this "far from known" (because of the sign it can hold only for `A_n`). Moreover, hearing by permutations would not pass to larger groups of finite index: `F wr Z/2` contains `F x F` with index 2 and is not heard, and the same holds for `F x F x S_3`, with index 6. This would settle the point that Gao and others call open, in the negative. All subgroups of `F x F` would be heard, too.

**If the answer is no.** Then no group that contains `F x F` is heard by permutations. In the table the pure braid groups on 5 and 6 strands, the braid group on 5 strands, the torus with 3 punctures and each right-angled Artin group that is still open and whose graph contains a square without diagonals would change from "open" to "no". The swap would no longer be needed for groups that contain `F x F`. But the question about larger groups of finite index would stay open, since our examples would say nothing about it. Also, a no would not say that finite groups hear `F` badly from one side: the obstacle could be in the two sides together.

**What would be a first step.** For a yes: a sequence of finite groups that satisfies 1 to 3 and has all norms right from the left alone. For a no: a fixed element of the group ring of `F x F` whose norm is too large, by a fixed amount, for every finite group with more than one element and all pairs of generators. We have not tried this.

## Where it comes from

The papers: M. Magee, arXiv:2503.21619 (survey); R. van Handel, arXiv:2510.12520 (survey); C. Bordenave and B. Collins, Annals of Mathematics 190 (2019); E. Cassidy, arXiv:2412.13941 (we quote the form in Theorem 2.5 of van Handel's survey); M. Barbieri and U. Jezernik, arXiv:2602.11905; Y. Shen and Y. Wu, arXiv:2511.02517 (a preprint; we read most of Section 4 of version 3 for the exact statement and did not check its proof); L. Louder and M. Magee, arXiv:2210.08953; M. Magee, D. Puder and R. van Handel, arXiv:2504.08988; M. Magee and J. Thomas, arXiv:2308.00863; M. Magee and M. de la Salle, arXiv:2312.03220; D. Gao, S. Kunnawalkam Elayavalli, A. Manzoor and G. Patchell, arXiv:2603.24502; D. Gao, S. Kunnawalkam Elayavalli and M. Mj, arXiv:2607.29571. On 16 December 2026 we read the passages on permutations and on larger groups in Magee's survey and in the paper of Gao and others, and searched the full texts of these two, of van Handel's survey and of arXiv:2210.08953, 2308.00863, 2312.03220 and 2607.29571 for mapping class groups, braid groups and automorphisms of free groups. None of them says anything about hearing these groups, except for the question about pure braids named above. From memory only: which braid groups and mapping class groups contain `F x F` or `F x F x F`, the facts on braid groups and `Aut(F_2)` in the column "why", Jordan's theorem, the free groups generated by twists, and the theorem of M. Kambites that a right-angled Artin group contains `F x F` exactly if its graph contains a square without diagonals.

## Who has checked this

Two AI readers. The first one read a version without the section "With finite company", corrected three entries of the table and several sentences, and had the idea for part 1 of the theorem. The second one read the corrected page, except for the row on `SL_3(Z)`, found no wrong "yes" or "no", asked for the small repairs that are now made, and wrote the [review of the theorem](../research-reviews/free-times-finite-has-strong-permutation-models-proof.md). Both compared the page with the texts of seven of the papers. They did not check the proofs of the quoted theorems. The repairs were not read again. The row on free products was added after that; only the author has checked it. The section "The modular group" is newer still. A third AI reader read it line by line with the paper of Shen and Wu, found the theorem correct, extended the first remark under "More groups" to `Z/3`, and wrote the [review](../research-reviews/amenable-by-modular-has-strong-permutation-models-proof.md). Its repairs are made and were not read again. No human expert has checked the page.

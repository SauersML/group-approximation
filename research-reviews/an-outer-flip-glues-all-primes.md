VERDICT: correct
REVIEWER: ref-22
PROVER: ga-inclusions

SHA-256, first 16 digits, of the files that this review is about:

- statement `every-space-of-primes-lies-below-one-prime.md`: d87c54f497300b4f
- proof `an-outer-flip-glues-all-primes.md`: 2cf50dad699be43a
- note `when-a-prime-opens.md`: 584910b0c646ab5f
- picture `when-a-prime-opens.svg`: d451c92bb9cd2d6b

Also used: `src-spectrum-of-a-group-proof.md` 1221a461674995da, `finite-changes-touch-finitely-many-primes.md` c83e5637a4a86268, one paragraph of `characters-count-the-touched-primes.md` 39e756b8d25ca80b, and the statement page `fp-groups-with-infinitely-many-primes` 2cf1117f7f43508f, only to compare the quotation.

I read these pages in full in an earlier version (statement 378e2dc17dfdf08e, proof c43e82f2dfa96d2d, note c2f663d193a7d8d8, the same picture). For the present version I looked at a complete list of the differences, checked every changed sentence, and read the note again as a whole. After that the note was changed once more (from 12c9f6e640c33013): a new paragraph "Finitely presented groups", and one open question instead of two. I checked these changes in the same way.

# Result

I looked for an error in every step and found none in the mathematics. Theorems 1 and 2, the example, and items 3 to 6 are proved. I asked for four changes of wording, listed next. All are done, and nothing is open.

# Requested changes, all done

1. Title of the proof page: the hypothesis "trivial centre" was missing, and without it the title was false (see 11 below). Done.
2. Attribution of item 5: Garrido and Wilson, arXiv:1301.6419, Corollary 3.1. Done.
3. Note: "All groups in this note are finitely generated." Without this the finiteness statements are false. Done.
4. Note: the sentence on who read the proofs. Done.

The optional suggestions were taken too: the quotient space in Lemma 1, the subgroup in item 5, the parity of a word, the reason in the former open question 1 (which is now answered and gone), trivial centre in the open question that remains, "nonempty", and the sentence on groups without proper subgroups of finite index.

# What I checked, and how

All by hand, from the definitions.

**1. Lemma 1.** `J` is closed under clopen subsets (components) and finite unions (`V ∪ W` is `V` and `W \ V`). A clopen set that misses `F` is compact and covered by members of `J`, so it is in `J`; the converse is the definition of `F`. So `X(H)` is in `J` only if `F` is empty.

- (1) If `hf` commutes with `H_V`, then `f(x) = h^-1 x h` on `H_V`. Right. With `V = X(H)` this gives `C_G(H) = 1`.
- (2) `h^-1 f` commutes with `H_V`; together with the complement of `H_V` in `H` and `H_V` itself it generates `G`. (F0) applies because the centre of `G` is trivial.
- (3) `[a(h),a(k)] = [h,a(k)]` is in `H` and in `A`. Perfectness of `H` is used exactly here. An element of `A` outside `H` commutes with `B`, so with `H_V`, so `V` is in `J`. If neither factor is in `H`, then `X(H)` is in `J`, a contradiction.
- The map `D -> D ∩ H` respects intersections, and complements by (3). Its kernel is trivial: `D ∩ H = 1` gives `D = H_V` with `V` empty, or `D` the complement of `H_V` with `V = X(H)` in `J`, which is excluded. So it is injective.
- The image: the clopen sets that miss `F` or contain `F`. These are the clopen sets of the quotient. The quotient is compact, Hausdorff and totally disconnected, because a point outside `F` and `F` are separated by a clopen set. So it is the Stone space. The page now says this.
- One-point `X(H)` and `F = X(H)` are covered: then `J` contains only the empty set.
- Remark: for the primality statement the hypothesis `f(H_V) = H_V` is not needed. An element `hf` that commutes with `H_V` forces it.

**2. The groups and the flip.** I read Sections 1, 4 and 5 of the earlier proof line by line with the field of nine elements and with an arbitrary closed embedding of the space. Section 4 is about an arbitrary ring with 1. Section 5 uses only `1 != -1` in `K`. The cocycle has values in `{1,-1}`, so the Frobenius map on the values is a ring automorphism that fixes all `u_g`. The proof that it is not inner is right: `g` acts from the left and commutes with right multiplication by `i`, the flip changes the sign of `i`, so `2 f(v) i = 0`, and 2 and `i` are units. Perfectness and the direct factors of `H_U` are right.

**3. The sign.**

- At `o` all `c_n` are 1, so the fibre of the ring at `o` is the ordinary group algebra of the lamplighter group. `a_0 -> 1`, `t -> 1` is its augmentation. So the evaluation is a ring homomorphism, with 1 going to 1 because `o` is in `V`. It maps `E_3` into `SL_3(K)`, and `det(-1) = -1`, since 3 is odd, and `-1 != 1` in `K`.
- The factorization over a noncommutative ring: first entry `u v (vu)^-1 = u v u^-1 v^-1`; second entry `u^-1 v^-1 v u = 1`. Right as written, with this order.
- Whitehead: `diag(w, w^-1, 1)` is in `E_3(S)` for every unit `w` of every ring with 1. All three matrices have this form.
- `[a_0,a_n] = c_n = -1` on `V_k`. The three matrices with one entry `-1` multiply to the scalar matrix `-1`. The groups `E_3` of the finitely many pieces multiply to `E_3(1_V R_C)`. The element `(0,-1)` of `H_V` conjugates `(v,g)` to `(-v,g)`. So `m` is inner on `H_V`.

**4. Theorems 1 and 2.** Theorem 1 is immediate. The space `Y` in Theorem 2 is compact, metrizable (a countable disjoint union of compact metrizable spaces has a second countable one-point compactification) and totally disconnected. Every `Z_k` is clopen, and `U_k` contains the added point. Cases: all `Z_k` empty; no `Y_k` with an isolated point; finitely many nonempty `Z_k` (the added point is isolated); some `Z_k` empty and others not; `Y_k` one point. All are covered. In both cases the subgroup of index 2 is literally `H_Y x H_C`. In the first case the spectrum is `Z_k` and one isolated point, which is `Y_k`. In the second case `J` is the set of the `W` in `C` with `o` not in `W`, so `F` is `Y` together with `o`, and collapsing it leaves `C`. A nonempty space without isolated points is a Cantor set, so this is `Y_k`.

**5. Countably many groups in a class.** Right. The normal core of the common subgroup is used, the extension data are countable because a finitely generated group has countably many automorphisms, and the data determine the group.

**6. The example.** With products from right to left: `b s b^-1 = (2 3)`, `(1 2)(2 3) = (1 2 3)`, `s a s = (2 1 3) = a^-1`, `s b s^-1 b^-1 = s (2 3) = a`. All right. For odd `n` the rotation `b` is even. The proof that `G` is prime is right. I also read Section 6 of the earlier proof for the spectrum of `H`.

**7. Items 3 and 4.** I read Sections 2, 3 and 4.1 of arXiv:1304.5144 in the text file. For `U = G` every subgroup is bounded, *locally normal* means that the normalizer has finite index, and the quasi-centre is the set of elements with finitely many conjugates. A direct factor of a subgroup of finite index is locally normal. So the lattice of Definition 4.3 for `H = U = G` is the `D(G)` of the page, and Theorem 4.5 applies. It needs no residual finiteness. The formulas for meet, join and complement agree with Section 2.2, Corollary 3.17 and Lemma 4.1 there. Lemma 4.4 is used correctly. The embedding of the algebra of `H` into `D(G)`, the surjection of Stone spaces, and the argument with atoms are right; in the last one the product of the two subgroups has trivial centre because it is a direct factor of a subgroup of finite index of `G`.

**8. Item 5.** Every bullet is right.

- The finite spectrum: two orbits would give two nontrivial normal subgroups of `T` with trivial intersection. The companion theorem is applied with `H` as the big group and `M` as the subgroup, which is the right way round.
- Corollary 3.17 (for `(T,T)`) says that `C_T(M)` depends only on `[M]`, because `M` is C-stable by Lemma 4.1. Then `C_T(C_T(M))` depends only on `[M]`; if `M x M'` has finite index, it meets this product in `M`, so it belongs to `[M]`. The citation is correct.
- The statement for one strongly prime factor needs only that it is a direct factor of a subgroup of finite index, so "by the proof of item 4" is justified.
- The facts on `T` that are quoted (just infinite, torsion) are standard. The subgroup `B` is now named: the normal closure of `(ab)^2`. I checked this by hand. With `b = (a,c)`, `c = (a,d)`, `d = (1,b)` one has `(ab)^2 = (ca,ac)`, and `[ac,b] = (ab)^2`, so `[(ab)^2,d] = (1,(ab)^2)` is in `B`. The stabilizer of the first level maps onto `T` in each half, so `B` contains `1 x B`, and, by conjugation with `a`, also `B x 1`. As `T` is just infinite, `B` has finite index in `T`, and so `B x B` has finite index in `B`.

**9. Item 6.** `a_i a_j = c_|i-j| a_j a_i` agrees with the source. The finite simple quotient determines a point `y`. `A_m = A_0` gives `y_j = y_(j-m)` for `j > m`, and `-1 != 1` in the quotient because `K` embeds. `j = m+1` and `j = 2m+1` give that `1+m = 2^a` with `a >= 1` and `1+2m = 2^(a+1) - 1` are powers of 2; the second is odd and at least 3. Contradiction. The argument that all `J_ij` coincide and form a two-sided ideal is right, and so is the step to `R^3`. A group with trivial centre and without proper subgroups of finite index has only infinite conjugacy classes apart from 1, and `D(G)` is the algebra of its direct factors.

**11. Titles.** The title of the statement is right (with *space* = nonempty space, as defined on the page). The title of the proof page is right in its present form. The earlier one omitted that the centre is trivial, and was false. Example: `SL_2(5)` is perfect, its only direct factors are 1 and itself, and conjugation by the matrix with rows `(0,1)` and `(2,0)` is an automorphism of order 2 that is not inner (the square of the matrix is a scalar, its determinant is 3, not a square modulo 5). The semidirect product has `-1` in its centre, so it is not prime.

# The note

- *Pairs with the swap.* True for every nontrivial `P` with trivial centre: let `G = A x B` and let `A` contain an element outside `P x P`. If `(p,q)` is in `B`, then `p` and `q` are conjugate, and this holds for `([p,r],1)` too, which is in `B`. So `p` is central, and `B ∩ (P x P) = 1`. So `B` has order at most 2 and is central, so `B = 1`.
- *Pairs of the same parity.* True for a homomorphism onto a group of order 2. The note now uses the length of a word. This is well defined, because cancellation changes the length by 2, and it is such a homomorphism.
- *A finite change touches only finitely many primes.* The statements agree with the companion theorem. They need finite generation, which the note now assumes at the start. Example without it: in the infinite direct sum of copies of the pairs with the swap, take the elements with an even number of swaps. The index is 2, and every prime is touched.
- *The short reason.* The note now says that each separate part with its own share gives a new homomorphism from `G` to one fixed finite group, and that a finitely generated group has only finitely many of these. For finite index this is exactly the new paragraph "`E` is finite" of the companion proof. I checked that paragraph: `f_i` is the projection of `G` onto `G_(W_i)`, followed by the map to `Q`; it is not trivial on `G_(W_i)`, and all other `f_j` are trivial there; so the `f_i` are different and not trivial, and there are fewer than `|Q|^d` such homomorphisms. For finite kernels it is a fair summary: there the target is a group of prime order dividing the order of the centre of `N`, and finitely many such groups lie in one finite group.
- *Two generators, many spaces in one family, the right notion, the warning, nothing is excluded.* All follow from the theorems. The numbers of primes grow without bound because `T` has subgroups of finite index with `2^n` direct factors. The last sentence of "Nothing is excluded" is item 6.
- *Finitely presented groups.* This paragraph replaces the former open question 1, which asked for a finitely presented prime group with a subgroup of finite index that has infinitely many primes. The first sentence on `G` is quoted correctly: it is part 3 of Theorem 2 of `fp-groups-with-infinitely-many-primes`. I did not check the proof of that theorem; it has its own referee, and this paragraph of the note depends on it. The rest follows: `G x G` is finitely presented and has index 2 in the group of pairs with the swap, so this group is finitely presented; it is prime by the argument in the first item of this list, which needs only that `G` is not trivial and has trivial centre, not that `G` is prime; and the spectrum of `G x G` is the disjoint union of two Cantor sets, which is a Cantor set.
- *The open question.* Well posed; the groups are assumed to have trivial centre.
- *The picture.* I rendered it and looked at it. The captions are true. "Splits into finitely many" is right for finite kernels, by the companion Theorem 2.
- *Last section.* "The proofs were read by AI referees, not all by the same one. No human expert has read them." As far as I can know this is true, and it is fair to a stranger: known things are called known, and the lack of a human check is stated.

# Attribution

Six calls of WebSearch; one failed because of a usage limit and was repeated in other words, so five gave results. Topics: indecomposable groups with subgroups of finite index that have infinitely many direct factors; the local decomposition lattice for discrete groups and which Boolean algebras occur; strongly indecomposable groups and uniqueness up to commensurability; Wilson's structure lattice and Grigorchuk's group; Boolean algebras of direct factors and extensions by an involution. I saw titles and excerpts. Nothing states Theorem 1, Theorem 2 or item 6. This is a short search.

One paper had to be named, and is named now. A. Garrido and J. S. Wilson, *On subgroups of finite index in branch groups*, arXiv:1301.6419, define `b(H)`, the largest number of infinite normal subgroups of `H` that generate their direct product, and Corollary 3.1 there says that for `H` of finite index in a branch group this number is finite and is the maximal number of orbits of `H` on a layer of the tree. For Grigorchuk's group, where all nontrivial direct factors of such `H` are infinite, this gives the finite spectrum in item 5, with at most as many primes as the index of `H`. I have now read the definition of `b(H)` and Corollary 3.1 in the text file of the paper, and the sentence in the statement is right.

I checked in the text files: the definition of Paris (infinite, all subgroups of finite index indecomposable) and his uniqueness theorem; Theorem 1.1 of arXiv:2409.01655, which credits Wilson (1971, Theorem 6). Both are quoted correctly.

# What I did not check

- The companion theorem on finite changes, except the paragraph "`E` is finite" and that the theorem is applied correctly in item 5.
- The theorem on finitely presented groups that the note quotes.
- Sections 2 and 3 of the earlier proof, beyond the facts that are used here.
- The quoted facts on Grigorchuk's group in the original papers or in the book of de la Harpe; the theorem of Jónsson; the paper of Wilson.
- Who found which step, and the searches of others.
- The first version of the files (names beginning with v1). I did not open it, and I did not look for the earlier review.

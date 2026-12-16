VERDICT: correct
REVIEWER: qi-reader-4
PROVER: ga-qi

Date: 16 December 2026

Pages under review: `mf-not-visible-in-unlabelled-cayley-graphs` and `mf-not-visible-in-unlabelled-cayley-graphs-proof`.
Also read, because the MF half rests on them: `free-generalized-wreath-over-residually-finite-group-is-mf` with proof, and `free-kernel-tree-actions-embed-in-free-generalized-wreath` with proof.

"Correct" is meant for the definition of MF that the proof page gives (embedding of the group in the unitary group of a norm corona). For one stronger definition that is also in use, part 2 of the theorem would be false; see "Definition of MF". The statement page must therefore say which definition it uses.

## Real errors

In the paper: none found.

In the cited page `free-generalized-wreath-over-residually-finite-group-is-mf-proof`: two false sentences, both harmless and easy to repair.

1. Section 4, case `q != 1`: "`||(Phi_n(f,q) - 1) xi|| = sqrt(2) ||xi||` for every `xi`" is false. If `q_n(q)` has order 2 and `f = 1`, then `delta_1 + delta_q` is fixed. It is true for every `xi` that lives in one fibre, and this is enough for the norm bound `sqrt(2)`. Repair: "for every `xi` supported in one fibre".
2. Section 5: "`E^±(Y)` is countable because `Gamma` is" is false for an arbitrary tree. Repair: first replace the tree by the invariant subtree spanned by one orbit of vertices, which is countable. The Bass-Serre trees used in the paper are countable, so nothing changes there.

## What I checked, and how

All by hand, line by line. No computation.

**Section 0.** `g v g^(-1)` sends `(a,s)` to `(a, s + <v, g^T a>) = (a, s + <gv, a>)`, so the formula is an action of `P` by automorphisms, and `c` is fixed. `V` is the ascending HNN extension as claimed (`V` is the union of the `t^(-n) P t^n`, extended by `<t>`). Both amalgams are over the finitely generated `P`, so both groups are finitely presented. `V` is a finitely generated group of rational 4 x 4 matrices, so it is residually finite.

**Section 1.** The kernel of `E -> V` meets the conjugates of `V` and of `P` trivially and those of `D` in the `A_x`. The quotient of the tree by the kernel is a star with centre `V/V`, leaves `V/P` and trivial edge groups. So the kernel is the free product of the `A_x`, `x` in `V/P`. The index set is the same for both groups because `V` and `P` are the same. The set `S` with the 15 nontrivial elements of `A` is finite, symmetric and generating. The edge rule "`n = m` and `v^(-1) w` in `S`, or `v = w` and `n^(-1) m` a nontrivial element of `A_(vP)`" is right, and it uses only the free product with its family of subgroups. So the graphs are isomorphic.

**Section 2.** The map `E_1 -> V x A` is injective on both vertex groups, so its kernel acts freely, and without inversions because the tree has two types of vertices. `V x A` is residually finite. The corollary is quoted correctly and its hypotheses hold. For `E_2/<<c>>`: `c` is central in `A x| P`, so the quotient is `V *_P (B x| P)`; the action of `P` on `B` factors through `SL_3(Z)` and extends to `V`; `B x| V` is residually finite. So this quotient is MF. By Section 3 every homomorphism from `E_2` to an MF group kills `c`, so the claim about the largest MF quotient holds.

**The cited page.** I checked the choice of the finite quotients (the separation of the points `p_z` by more than `3n`), the Lipschitz bound, covariance, and injectivity in both cases; also the covering, the cocycle identity and the injectivity of the edge word on the second page. Apart from the two sentences above, both proofs are right. As a cross-check, the MF half can be seen without the corollary: let the lamp at a point `y` be `B(y) rho(a) B(y)^*`, with `rho` a finite-dimensional representation and `B` a slowly varying unitary. This works for free lamps of finite order.

**Section 3.**

- (3.1) `v` sends `psi_w` to `psi_(w+v)`, `g` sends it to `psi_(gw)`. The stabilizer of `psi_0` is `{(v,g) : v even}`, which is `T = t P t^(-1)`. The eight corners are conjugate and add up to `(1 - theta(c))/2`. Correct.
- (3.2) Conjugation is 2-Lipschitz in the operator norm, so `pi` is a homomorphism into the unitary group of the corona `R`, and it extends to the full group C*-algebra. Correct.
- (3.3) `p_P <= p_T` and `p_T = t p_P t^(-1)` hold in every unitary representation of `E_2`, hence in `C^*(E_2)`. It is not needed that `C^*(P) -> C^*(E_2)` is injective. `R` is finite because `y_n^* y_n` and `y_n y_n^*` have the same spectrum. I computed all four terms of `y^* y` and of `y y^*`; the claimed values are right.
- (3.4) The difference `u e_n u^* - e_n` has rank at most `2 r_n`, so after division by `sqrt(r_n)` its size is at most `sqrt(2)` times its operator norm. The product `e_n u e_n u^*` has rank at most `r_n`, so its trace divided by `r_n` is at most its norm. `phi` is a state on `R`, not a trace, and nothing else is asked of it. The GNS step is right: `phi(pi(p_T)) = 1`, so `phi(pi(p_P)) = 1`, so `eta` is fixed by `P`, against `phi(pi(z)) = 0`.
- Hidden commutation: only `A` itself has to be commutative, for the orthogonal projections `e_psi`. Lamps at different places are never assumed to commute. Hidden trace: only the usual trace of a matrix is used; no trace on `Q` or `R`.

**Section 4.** `K` has one orbit of vertices `E/V` and orbits `t^n D`, `n` in `Z`, with edge groups `P_n`; so `K` is the stated amalgam. As `P_n` lies in `P_(-k)` for `|n| <= k`, the subgroup `K_k` is the stated amalgam, and the `K_k` increase to `K`. `C` is the kernel of the reduction of `P_(-k)`, because `2^(-k)Z / 2^(k+1)Z` is a module over `Z/2^(2k+1)`. For `n <= k` a translation in `(2^(k+1)Z)^3` acts on `A_n` as an element of `(2^(k+1-n) Z)^3`, which lies in `(2Z)^3`; so `C` centralizes `A_n`. `C` is normal in `P_(-k)`, so in `P_n`, so in `D_n`. The quotient is a finite tree of finite groups with injective edge maps, so it is virtually free. The preimage of a free subgroup of finite index splits as `C` with a free group; Malcev's theorem applies because `C` is finitely generated and residually finite. Elek and Szabo is used in the right direction: normal subgroup sofic, quotient amenable.

**Property (T).** `Z^3 x| SL_3(Z)` is a lattice in `R^3 x| SL_3(R)`, which has (T); standard. For `T` one does not even need finite index: `T` is conjugate to `P`, so it is isomorphic to `P`.

## Definition of MF

- Carrion, Dadarlat, Eckhardt, Definition 2.7 (in our words): a countable group is MF if it embeds in the unitary group of the norm corona of matrix algebras for some increasing sequence of matrix sizes; they remark that the sequence `1,2,3,...` is enough. The paper allows any sequence `d_n`. That is equivalent (add identity blocks), and part 3 is then proved for all sequences.
- Shulman, Definition 3: the same, for `prod M_n / directsum M_n`. Her footnote 2 says that a stronger property is also called MF.
- Stronger use 1: the *full* algebra `C^*(G)` is an MF algebra. **With this reading part 2 is false.** `C^*(V)` is not even a finite C*-algebra: `p_P` is a proper subprojection of its conjugate `p_T` (look at the vector `t P` in `l^2(V/P)`). This is Theorem 3.1 with Example 3.2 of Eckhardt, for exactly this group `P`. As `V < E_1`, neither `C^*(E_1)` nor `C^*(E_2)` is MF.
- Stronger use 2: the *reduced* algebra is MF, with or without good traces (Schafhauser; Gao, Kunnawalkam Elayavalli, Manzoor, Patchell). Part 3 holds for this too. Part 2 is not proved for it; `E_1` contains `SL_3(Z)`, and I do not know whether its reduced algebra is known to be MF.

So the statement should give the definition and one sentence on the stronger ones.

## Sanity tests

- **`E_1` in Section 3.** The argument stops at (3.1): `P` centralizes `A`, so it fixes every character of `A`, and there is no `z`. One can try the lamp `t A t^(-1)` instead. Its corners are fixed by `T` and moved by `P`, but `e'` and `z e' z^(-1)` are free from each other and not orthogonal, so the second estimate of (3.4) fails. Step (3.3) then only says that `e'` and `z e' z^(-1)` agree up to a small part of the rank of `e'`. The model on the cited page behaves in this way. No contradiction.
- **`E_2` and soficity.** For approximations in the normalized Hilbert-Schmidt norm the maps `pi_n` need not be almost multiplicative in the operator norm of `B(HS_n)`, so there is no homomorphism to `R` and no Kazhdan projection there. No contradiction.
- **Finite quotients.** In a finite quotient of `V` the images of `T` and `P` are equal, so every finite quotient of `E_2` kills `c`. This agrees with part 3. It also shows that no subgroup of finite index in `V` removes the twist, as it must be, since a group with an MF subgroup of finite index is MF.
- **Shulman, Theorems A and B.** Theorem A is about doubles `A *_C A`; `E_2` is not a double. Theorem B says that `A *_C B` is MF exactly if `A` and `B` have embeddings in the corona that agree on `C`. Section 3 shows that such a pair does not exist for `V` and `A x| P`. No contradiction. `E_1` is the finite-lamp case of `symmetric-double-weak-mf`, which gives the same answer.
- **Gao and others, Theorem 1.1** (amalgams `G *_H (H x L)`, reduced algebras) needs `H` separable in `G`. `P` is not separable in `V`, so the theorem says nothing about `E_1`.

## Is it known?

I found no earlier statement that MF is not a quasi-isometry invariant, and no such pair. A few searches are not a proof of novelty. Two ingredients are in the public literature and should be named on the page:

- Eckhardt, arXiv 2608.28772: Theorem 3.1 is step (3.3), for every finite C*-algebra, with this `P` as Example 3.2; Theorem 4.3 gives non-MF groups by conjugation on Hilbert-Schmidt matrices.
- Fournier-Facio, appendix to arXiv 2610.09524: Theorem A.8 replaces the wreath product by any action on a Boolean group `A` with `A^P != A^T`.

Neither covers `E_2`. Their lamps commute. Also, in our `A` the fixed points of `P` and of `T` are the same group `<c>`; the difference is only visible in the characters. This is a real difference, and one sentence about it would help the reader.

## Missing words and unclear places

1. Statement page: the definition of MF is only on the proof page. Add it, with the remark that part 2 is false for "the full C*-algebra is MF" and not shown for "the reduced C*-algebra is MF", while part 3 holds for all of them.
2. "What was known": cite the two papers above directly. Now the mechanism is credited only to our own pages.
3. (3.3): "As `q_P (1 - q_T) = 0`, we get ..." is enough for `y^* y`. For `y y^*` one also needs `q_P pi(t)^* = pi(t)^* q_T`, so that the mixed terms vanish. Add it.
4. (3.2): say that `tr` is the usual trace, not divided by `d_n`.
5. (3.4): say that `e_n u_n(z) e_n u_n(z)^*` has rank at most `r_n`; this is why the trace is bounded by the norm.
6. (3.3): `T` has (T) because it is conjugate to `P`; say this, or "finite index".
7. Section 1: "By Bass-Serre theory" hides the reason. Add: the kernel meets the conjugates of `V` and of `P` trivially, and the quotient of the tree is a star.
8. Section 1: `A - 1` can be read as an element of the group ring; write "`A` without `1`". Let `S` not contain `1`.
9. Section 2: say that `c` is central in `A x| P`, so that its normal closure there is `<c>` and `P` still embeds.
10. "Where finite dimension is used": the last sentence ("This is the reason why ...") is not a reason as it stands. The reason is that errors that are small in the normalized Hilbert-Schmidt norm give no homomorphism into `R`.
11. End of Section 4: write "increasing union of residually finite groups, so sofic".
12. External inputs: give references. Elek and Szabo, "On sofic groups", Theorem 1; a source for property (T); Malcev's theorem on split extensions.
13. The page `qi-classes-with-no-group-that-can-be-imitated` lists as unknown whether there are two quasi-isometric groups of which only one is MF. This paper answers it; that page needs an update. Its remark about announced work on `Sp(16,Z)` also belongs to the first question under "Open" here.
14. Status line: add that no priority is claimed and what was searched.
15. Optional: both groups act simply transitively on the vertices of the same locally finite graph, so they are uniform lattices in its automorphism group. So MF is also not shared by uniform lattices in one locally compact group, and it is not invariant under measure equivalence.

## Sources opened

- Carrion, Dadarlat, Eckhardt, arXiv 1210.4050v3: pages 1 to 8, PDF.
- Shulman, arXiv 2603.13564v3: pages 1 to 10, PDF.
- Eckhardt, arXiv 2608.28772v1: all, PDF.
- Fournier-Facio, Sauer, Schesler, arXiv 2610.09524v2: only through an automatic summary of the text, not read in the original.
- Gao, Kunnawalkam Elayavalli, Manzoor, Patchell, arXiv 2603.24502v4: only through an automatic summary.
- Elek and Szabo, arXiv math/0305352, and sources for property (T): only excerpts in search results.
- Pages of our repository: the two cited pages with their proofs, `wreath-sofic-not-mf`, `symmetric-double-weak-mf`, and working copies of `soficity-not-visible-in-unlabelled-cayley-graphs`, `qi-classes-with-no-group-that-can-be-imitated`, `torsion-free-bilipschitz-pair-only-one-sofic`.

## Not checked

- The proofs of the external theorems (property (T), Malcev, Elek and Szabo, finite trees of finite groups are virtually free). They are used as standard facts.
- The proofs of the neighbouring pages that are only mentioned for comparison.
- Items 2 and 3 of `free-kernel-tree-actions-embed-in-free-generalized-wreath`; they are not used here.
- Whether `C^*_r(E_1)` is MF.
- Novelty beyond a few web searches.
- No computer experiment and no formal proof.

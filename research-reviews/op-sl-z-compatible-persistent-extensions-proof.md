VERDICT: correct
REVIEWER: sld-referee-1
PROVER: op-dynamics

**Files read (SHA-256).**
- Claim: `241d9f84c4f5b24c7c77bf86e43ff1a9c7679edabf3d24c754bc24b73366cea8`
- Proof: `f175fe877f32163e556f90c3f27a0c39845dae624f1d77c6339bd23c79d1a6c3`

I read both files again after each revision. After the first reading, the credit paragraph was extended by the results of Calegari and Randal-Williams for large `d`, two standard facts were stated explicitly in the proof (finiteness of the cohomology groups, universal coefficients), step (2.2) was rewritten so that naturality now comes from a theorem that states it (a version in between cited a passage that did not contain what was needed), it was added that the finite-index subgroups of `E_d` have the subgroup of order `p` of `A` in common, and the remark on soficity for `d = 3, 4, 5` now says "no proved result" and reports an announcement in Thom's preprint. No numbered statement changed. This review is about the files as they are now.

## Attempts to break the claim

- **d = 4.** `H^3(SL(4,Z),Q)` is not zero (Lee and Szczarba, not opened), so a proof that works in each `d` separately could fail there. The proof is safe: it kills the class at `d = 7`, where stability applies, and restricts it to `d < 7`.
- **d = 3.** The class could become zero modulo `p^j` on restriction to `d = 3`. Step (2.4) excludes this by choosing `j_0` at `d = 3`.
- **p = 3.** No step needs `p > 3`. That `p` is odd is used for the 2-group `D_d`, and in (2.2) for the hypotheses on the group `U_d`, which hold for `p = 3` too.
- **b = 1.** `D'_1` is trivial, and item 3 is trivially true.
- **Quantifiers.** `k` depends on `j` and not on `d`, in the statement and in the proof.

## What I checked line by line

**(1.1).** Re-derived. The row `s = 1` of the limit spectral sequence is zero, and the exact sequence follows. It is Hill's equation (2) in Section 4.2. The middle term does not depend on `L`, because the normal finite-index subgroups of `L` are cofinal among the finite-index subgroups of `G_d`. Naturality holds in the cases that are used: `Lambda_d` in `G_d`, `Lambda_d` in `Lambda_(d+1)`, and `G_d` in `G_(d+1)`.

**(2.1).** Compared with the source. Theorem 4.11 of van der Kallen gives surjectivity for `n >= 2m+e-1` and injectivity for `n >= 2m+e`, with `e = max(1, sdim)`. Convention 2.2 allows `sdim = 1` for `Z` and for `Z/p^k`. So there is an isomorphism for `d >= 7` if `m = 3`, and for `d >= 5` if `m = 2`. The bound does not depend on `k`, so the limit over `k` is justified. The limit over `j` is justified by the finiteness stated in the conventions.

**(2.2).** Compared line by line with Huber, Kings and Naumann, https://arxiv.org/abs/0904.3863 (HKN below). Right.

- *Coefficients.* `H^3_cts(K_d,Z_p) ⊗ Q_p = H^3_cts(K_d,Q_p)`, because continuous functions on a compact group with values in `Q_p` are bounded.
- *The group.* HKN, Theorem 3.1.1, asks for a compact saturated group of finite rank that is equi-`p`-valued with values of the filtration in `(1/e)Z`. By Example 3.3.1 this holds for the kernel of `G(Z_p) -> G(F_p)`, `G` smooth and separated over `Z_p`, with `e = 1` if `p` is odd. Here `G = SL_d`.
- *The module.* `Q_p` is complete, and its topology has a basis of `Z_p`-submodules. With trivial action the group ring acts through the augmentation. This extends to the saturated group ring, because `Z_p` is saturated. So `Q_p` is allowed. Example 3.3.1 says this for `Z_p`, and one can also take `Z_p` there and tensor with `Q_p`.
- *The Lie algebra.* It is `p sl_d(Z_p)`, the logarithms of the elements of `U_d` (HKN, Examples 2.6.7 and 2.6.8). With coefficients `Q_p` its cohomology is that of `sl_d(Q_p)`. Item (1) of the theorem gives the isomorphism; item (2) only says that it is Lazard's.
- *Naturality.* Item (3) asks for a filtered homomorphism and, in addition, that the graded Lie algebra of the target group is generated in degree `1/e`. For `e = 1` and odd `p` Example 3.3.1 says this, so it holds for `U_(d+1)` and for `U_d`. The proof does not mention this second condition, but it is met. The filtration of `x` in `U_d` is the largest `n` with `x = 1` modulo `p^n`. The block inclusion and the conjugations by elements of `K_d` preserve this number. On logarithms they induce the block inclusion of `sl_d` in `sl_(d+1)` and the adjoint action.
- *From `U_d` to `K_d`.* The class of `tr(X[Y,Z])` is not zero for `sl_d`, `d >= 2`. It spans `H^3` (Hill, Lemma 6), is invariant under the adjoint action, and restricts to the class of the same form. So `K_d` acts trivially on `H^3_cts(U_d,Q_p)`. With coefficients `Q_p` the higher cohomology of the finite group `K_d/U_d` vanishes, so restriction from `K_d` to `U_d` is an isomorphism on `H^3`. The square of restrictions for `K_(d+1)`, `K_d`, `U_(d+1)`, `U_d` commutes, and the statement follows.

**(2.3).** Re-derived. In the limit over `j` the contribution of `H^4(G_7,Z)` vanishes, because this group is finitely generated and the maps are multiplication by `p`. Borel's stable real cohomology starts in degree 5, and integral stability of `H_3` brings `H^3 = 0` down to `d = 7`. One power of `p` is used for all `d`, so compatibility is kept.

**(2.4) and (3.1).** Right. In (3.1), for `d > 7`, two classes with the same restriction to `K_7` are compared, and restriction is injective there.

**The four bullets, (3.2) and the limit.** Right. `C_d` is not empty by exactness, first for `G_d` and then for `Lambda_d`. It is finite because `Lambda_d` is finitely presented. Restriction maps `C_(d+1)` to `C_d`. An inverse sequence of nonempty finite sets has a nonempty limit, so there is one compatible sequence for all `d` at once.

**Item 1.** Right, with the added sentences. The argument shows that no finite-index subgroup `V` of `E_d` has `V cap A = 1`. As `A` is finite, the intersection of all groups `V cap A` is already the intersection of finitely many of them, so it is `V_0 cap A` for one finite-index subgroup `V_0`, and it is not trivial. A nontrivial subgroup of a cyclic `p`-group contains the subgroup of order `p`. The paragraph "What does not follow" says the same and not more.

**Items 2 and 3.** Right. In item 3, `[x,t]` is a homomorphism in `t` because it is central, and it goes from a 2-group to a group of odd order.

## Weakest point

Step (2.2) together with (2.4). Everything for `d < 7`, and so the cases `d = 3, 4, 5`, rests on the injectivity of restriction from `K_7` to `K_3` on rational `H^3`. This is imported: it needs the naturality in HKN, Theorem 3.1.1 (3). The theorem says exactly what is needed. I read the part of its proof that treats naturality, but I did not check the whole proof, and it builds on Lazard.

## What I did not check

- **Not opened, used from general knowledge:** the congruence subgroup theorem (Bass, Milnor and Serre; Mennicke), Borel (1974), Borel and Serre, and property (T) of `SL(d,Z)` for `d >= 3`. All are used in their usual form. I did not open Lazard's paper; the proof uses it only through HKN. I read the arXiv version of HKN, not the published one.
- **Opened in the parts that are used:** Hill (Section 4.2, Theorem 6 with Table 1, Proposition 7, Lemma 6), van der Kallen (Convention 2.2 and Theorem 4.11, two scanned pages), Calegari (Theorems 0.1 and 0.2, Section 2.1, Lemma 3.2, Corollary 3.4), Randal-Williams (introduction, with Theorem A), HKN (Sections 2.1 to 2.4, 2.6, 3.1 and 3.3, and the end of the proof of Theorem 3.1.1 in Section 3.4).
- I did not check the mathematics of Thom's preprint, https://arxiv.org/abs/2612.24298. No numbered statement depends on it. The remark on soficity for `d >= 6` agrees with the claim that it cites. For `d = 3, 4, 5` I compared the remark with the section "Work in preparation" on p. 11 of version 1. That section says, without proof, that Theorem A (flexible stability in permutations) has been extended in joint work to arithmetic subgroups of relative rank at least three over number fields, with the bound `d >= 4` for `SL`. It says nothing about finite extensions of these groups, and `d = 3` is not covered. The remark reports this correctly.
- The credit to another agent and the author's own searches cannot be checked from the sources.

## Titles, summary and credit

The titles and the paragraph "What does not follow" do not claim more than is proved. The credit paragraph agrees with the sources that I opened.

For `p > 3` and each large `d`, a class as in Calegari's Corollary 3.4 is nonzero in the limit over the levels `p^k`. I also see that it survives on all finite-index subgroups: the kernel of the map to the full limit is `H^2_cts` of the product of the `SL_d(Z_l)`, `l ≠ p`, with coefficients `Z/p`. This is zero, because `SL_d(F_l)` is perfect and its Schur multiplier has no `p`-part for `d >= 3` and `p` odd (a known fact that I did not look up). So the words "close to the literature" are fair. The claim and its proof do not use this remark.

I sent four web searches, and one of them returned an error. The other three found no statement of the claim. This does not show that it is new.

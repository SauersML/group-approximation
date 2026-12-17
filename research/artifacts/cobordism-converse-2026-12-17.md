**Proved on paper; read by AI agents only, by no human expert.** This text does not prove the cobordism hypothesis. It shows that the statement which is missing in our reduction follows from the hypothesis for all structures. One AI agent refereed it line by line on 17 December 2026; the corrections asked for are built in. It belongs to the open question `cobordism-hypothesis`.

# The converse of the reduction: the cobordism hypothesis implies P_k and P_k^(2)

17 December 2026. Notation and quoted facts are those of `research/artifacts/drafts-1217/cobordism-reduction-draft.md` ("the draft"): the statements CH_k with parts (1) and (2), P_k, P_k^(2); (E1) to (E4); Theorem U, Corollary U_j; Steps A to E of Theorem Q.
The facts (b1) to (b4) about bordisms are proved in `research/artifacts/cobordism-basic-facts-2026-12-17.md`. No Morse functions and no handles are used.

**Proposition.** Let n >= 1 and assume CH_k, parts (1) and (2), for all 0 <= k <= n. Then P_k holds for 1 <= k <= n, and P_k^(2) for 2 <= k <= n. This is true in both versions: for all (X,ζ), and for orientable ζ only.

**Corollary (with Theorems Q, R and Lemma O of the draft).**
- *Orientable version.* CH_k holds for all k <= n if and only if evaluation at the point is an equivalence Fun^⊗(Bord_1^fr, E) = E^≃ for every E in SM_1^d, and P_k^(2) holds for 2 <= k <= n.
- *Version for all ζ.* CH_k holds for all k <= n if and only if P_1 holds and P_k^(2) holds for 2 <= k <= n.

**What it does not say.** The proof uses part (1) of CH_k, which speaks about general (X,ζ). So it says nothing about a proof of the framed hypothesis alone, which is part (2). Whether such a proof could avoid P_k^(2) is not decided here.

## Proof of the proposition
Induction on k: let 1 <= k <= n and assume P_j for 1 <= j < k. Fix C in SM_k^d. Functors from a bordism category of dimension j < k to C land in ι_j C, which is in SM_j^d, so CH_j and P_j apply to them.
For V of dimension k let
- F(V) = Fun^⊗(Bord_k^V, C);
- G(V) = the space of pairs (Z_0, η), where Z_0 : Bord_{k-1}^V → C is symmetric monoidal and η : 1 → Z_0(S(V)) is nondegenerate;
- Φ_V : F(V) → G(V), Z ↦ (Z restricted to dimension <= k-1, Z(D(V))). It lands in G(V), because D(V) is the unit of an adjunction between the two hemispheres, by (b2), and functors preserve adjunctions.

**1. G(V) = C^≃ by evaluation at the point.**
*k = 1.* G(V) is the space of triples (x_+, x_-, η), η the unit of a duality. For given x_+ the pairs (x_-, η) form a contractible space, by (E4).
*k >= 2.* This is what Steps A to E of Theorem Q show. They use CH_{k-1}, CH_{k-2} and P_{k-1}. P_k is used there only once, in Step D, to say that the extensions of Z_0 are the η that are units of the adjunction θ ⊣ ε. Here that is the definition of G(V), so P_k is not needed.

**2. P_k for X = point.** The composite F(V) → G(V) → C^≃ is evaluation at the point, because the second map only looks at Z_0. By CH_k (2) the composite is an equivalence, and by 1 so is the second map. So Φ_V is an equivalence. It is a map over the space of all Z_0, and its fibre over Z_0 is P_k for V.

**3. P_k for (X,ζ).** Define F, G and Φ in the same way for every space X with a rank k bundle ζ; for G the η are families over X. Then F and G are contravariant functors on spaces over BO(k), and Φ is natural there: restriction to dimension <= k-1 is natural, the disc family D(ζ) → X pulls back to the disc family of a pulled back bundle, and "nondegenerate" is a condition at each point.
(X,ζ) is the colimit over x in X of the ({x}, ζ_x). F takes this colimit to the limit by CH_k (1). G does so by CH_{k-1} (1) for the sphere bundles, and by definition for the families η. So Φ for (X,ζ) is the limit of the maps Φ for the ζ_x, and nothing is chosen for each x. By 2 it is an equivalence. Its fibre over Z_0 is P_k for (X,ζ).
For k = 1 this covers twisted line bundles too; CH_0 takes the place of CH_{k-1}.

**4. P_k^(2), k >= 2.** For k = 2 it is P_2. For k > 2 take Corollary U_j with j = k-2, L = Bord_{k-1}^{(S(ζ),ζ_0)} and B = Bord_k^{(X,ζ)}; its hypotheses are (b1) and (b3), as in Theorem R. It says that the extensions of Z_0 to B are the extensions of Ω^{k-2}Z_0 to Ω^{k-2}B.
The equivalence of Theorem U is: restrict along BΩB → B, then take the adjoint. Together this is Z ↦ ΩZ. So the equivalence here is Z ↦ Ω^{k-2}Z, and the value on a disc, which lives in Ω^{k-2}, does not change. Hence both spaces of extensions are compared with the same space of nondegenerate families η. By P_k the first comparison is an equivalence. So the second one is too, and that is P_k^(2). ∎

**5. It stays inside orientable ζ.** Other bundles enter only in Steps A to C and in 3. They are ζ_0 over S(ζ), and the complements W ∩ w^⊥ over S(W). Each becomes the pullback of a bundle already in use after adding a trivial line. So w_1 = 0 is preserved. An orientable line bundle is trivial, so in rank 1 only (X, trivial line) occurs.

## Credit
The idea of Steps A to E is Lurie's, *On the classification of topological field theories*, https://arxiv.org/abs/0905.0465, section 3.1. After Example 3.3.34 he mentions a reformulation of the hypothesis through symmetric monoidal (∞,1)-categories. We did not find the corollary as a statement in print; we made one search aimed at it.
